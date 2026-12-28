#!/usr/bin/env python3
"""Prepare the web site's content from examples/.

  python3 lite/prepare.py <contents-dir> <lessons.json>
  python3 lite/prepare.py --landing <built index.html> <lessons.json>

* copies the notebooks to <contents-dir> for JupyterLite, with multi-line output
  data joined into strings (JupyterLite's table of contents expects strings);
* writes the playground's lessons (markdown and code cells) to <lessons.json>;
* with --landing, writes the learning paths into the built landing page.
"""
import html
import json, os, pathlib, re, shutil, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
# the lessons live in the private repository cascala/galileo-content (GALILEO_CONTENT)
EXAMPLES = pathlib.Path(os.environ.get("GALILEO_CONTENT", ROOT.parent / "galileo-content")) / "examples"

# The learning paths (titles, blurbs, the index's sections, levels, prerequisites and
# outcomes) are lesson content too: they live beside the lesson sources, in
# examples/src/paths.json. Paths in "hidden" are not lessons: the playground still opens them
# by their link (#lesson/<id>), but the lessons index, the landing page, the lesson pages, the
# search and the sitemap leave them out, and so does the notebook file tree. A path missing
# from "sections" is listed at the end of Mathematics with a warning.
CATALOG = json.loads((EXAMPLES / "src" / "paths.json").read_text())
GROUPS = [(g["id"], g["title"], g["blurb"], g["lessons"]) for g in CATALOG["groups"]]
HIDDEN = set(CATALOG["hidden"])
SECTIONS = [(f["id"], f["title"], [(s["title"], s["paths"]) for s in f["groups"]]) for f in CATALOG["sections"]]
PATHS = {k: (v["level"], v["prereqs"], v["outcome"]) for k, v in CATALOG["paths"].items()}


def text(src):
    return "".join(src) if isinstance(src, list) else src


def copy_contents(dest):
    dest = pathlib.Path(dest)
    if dest.exists():
        shutil.rmtree(dest)
    for nb in sorted(EXAMPLES.rglob("*")):
        rel = nb.relative_to(EXAMPLES)
        if rel.parts[0] in ("src", *HIDDEN) or nb.is_dir() or nb.name.startswith("."):
            continue
        out = dest / rel
        out.parent.mkdir(parents=True, exist_ok=True)
        if nb.suffix == ".ipynb":
            d = json.loads(nb.read_text())
            for c in d["cells"]:
                for o in c.get("outputs", []):
                    for k, v in o.get("data", {}).items():
                        if isinstance(v, list) and not k.endswith("json"):
                            o["data"][k] = "".join(v)
            out.write_text(json.dumps(d, ensure_ascii=False))
        else:
            shutil.copy(nb, out)


BAD = re.compile(r"[\x00-\x08\x0b-\x1f\x7f]")


def check_controls():
    """Fail the build on control characters in any notebook: in markdown they
    are a LaTeX backslash lost to a string escape ("\\bmod" -> backspace + "mod")."""
    bad = []
    for nb in sorted(EXAMPLES.rglob("*.ipynb")):
        for i, c in enumerate(json.loads(nb.read_text())["cells"]):
            parts = [text(c["source"])]
            for o in c.get("outputs", []):
                parts += [text(o.get("text", ""))] + [text(v) for k, v in o.get("data", {}).items() if k.startswith("text/")]
            for part in parts:
                m = BAD.search(part)
                if m:
                    bad.append(f"{nb.relative_to(EXAMPLES)} cell {i + 1}: {m.group()!r} near {part[max(0, m.start() - 30):m.end() + 10]!r}")
    if bad:
        sys.exit("control characters in notebooks:\n  " + "\n  ".join(bad))


SAVED = ROOT / "site" / "playground" / "saved"


def saved_outputs(cell):
    """A code cell's results as stored in the notebook, in the playground's output format.
    A plot keeps only its SVG picture (the interactive version appears when the cell runs)."""
    outs, err = [], None
    for o in cell.get("outputs", []):
        kind = o.get("output_type")
        if kind == "stream":
            outs.append({"text": text(o.get("text", ""))})
        elif kind == "error":
            err = {"ename": o.get("ename", ""), "evalue": o.get("evalue", "")}
        elif kind in ("display_data", "execute_result"):
            data = {k: text(v) for k, v in o.get("data", {}).items() if not k.endswith("json")}
            if "image/svg+xml" not in data and "application/vnd.plotly.v1+json" in o.get("data", {}):
                v = o["data"]["application/vnd.plotly.v1+json"]
                data["application/vnd.plotly.v1+json"] = v if isinstance(v, str) else json.dumps(v)
            if "image/svg+xml" in data:
                data = {k: v for k, v in data.items() if k in ("image/svg+xml", "text/plain")}
            # a notebook keeps a sound as an HTML player; the site has players of its own
            sound = re.search(r'src="data:audio/wav;base64,([^"]+)"', data.get("text/html", ""))
            if sound:
                data = {"text/plain": data.get("text/plain", ""), "audio/wav": sound[1]}
            out = {"data": data}
            if (o.get("metadata") or {}).get("galileo", {}).get("notes"):
                out["notes"] = True
            outs.append(out)
    res = {"outputs": outs}
    if err:
        res["error"] = err
    return res


def lesson(path, lesson_id):
    nb = json.loads(path.read_text())
    cells, title, saved = [], None, []
    for c in nb["cells"]:
        s = text(c["source"]).strip("\n")
        if not s:
            continue
        if c["cell_type"] == "markdown":
            if title is None:
                m = re.search(r"^#\s+(.+)$", s, re.M)
                if m:
                    title = m.group(1).strip()
            cells.append({"t": "md", "s": s})
        elif c["cell_type"] == "code":
            cells.append({"t": "code", "s": s})
            saved.append(saved_outputs(c))
    out_file = SAVED / f"{lesson_id}.json"
    out_file.parent.mkdir(parents=True, exist_ok=True)
    out_file.write_text(json.dumps(saved, ensure_ascii=False, separators=(",", ":")))
    title = title or lesson_id
    # "Differential geometry 1: Curves" -> "Curves"
    title = re.sub(r"^[A-Z][A-Za-z ]{2,40} \d+:\s*", "", title)
    out = {"id": lesson_id, "title": title, "cells": cells}
    # data files beside the notebook that its code names, e.g. read("penguins.csv"):
    # the playground fetches them from the JupyterLite contents (lab/files/...) before the lesson runs
    code = "\n".join(c["s"] for c in cells if c["t"] == "code")
    files = sorted(f.name for f in path.parent.iterdir() if f.is_file() and f.suffix not in (".ipynb", ".md")
                   and not f.name.startswith(".") and f'"{f.name}"' in code)
    if files:
        out["files"] = files
    return out


def lessons(dest):
    if SAVED.exists():
        shutil.rmtree(SAVED)
    found = {}
    for gid, gtitle, blurb, names in GROUPS:
        if names:
            items = [lesson(EXAMPLES / f"{n}.ipynb", n) for n in names]
        else:
            items = [lesson(p, f"{gid}/{p.stem}") for p in sorted((EXAMPLES / gid).glob("*.ipynb"))]
        if not items:
            continue
        level, prereqs, outcome = PATHS.get(gid, (None, [], None))
        found[gid] = {"id": gid, "title": gtitle, "blurb": blurb, "level": level, "outcome": outcome,
                      "prereqs": prereqs, "lessons": items}
    hidden = [found.pop(gid) for gid in list(found) if gid in HIDDEN]
    for g in found.values():
        g["prereqs"] = [q for q in g["prereqs"] if q in found]
    placed = {g for _, _, subs in SECTIONS for _, ids in subs for g in ids}
    stray = [g for g in found if g not in placed]
    if stray:
        print("prepare.py: paths without a place in SECTIONS, listed under Mathematics:", ", ".join(stray), file=sys.stderr)
    groups, fields = [], []
    for fid, ftitle, subs in SECTIONS:
        out = []
        for k, (stitle, ids) in enumerate(subs):
            ids = [g for g in ids if g in found] + (stray if fid == "math" and k == len(subs) - 1 else [])
            if ids:
                out.append({"title": stitle, "paths": ids})
                for g in ids:
                    found[g]["field"] = fid
                    groups.append(found[g])
        if out:
            fields.append({"id": fid, "title": ftitle, "groups": out})
    pathlib.Path(dest).write_text(json.dumps({"fields": fields, "groups": groups, "hidden": hidden}, ensure_ascii=False, separators=(",", ":")))


def landing(index, lessons_json):
    """Writes the learning paths into the built landing page (never the one in site/, which
    keeps the markers only): the data its star chart draws (one band per field, one
    constellation per path, one star per lesson) and a plain list with a link per lesson,
    grouped by field."""
    d = json.loads(pathlib.Path(lessons_json).read_text())
    fields, groups = d["fields"], d["groups"]
    index = pathlib.Path(index)
    page = index.read_text()
    start, end = "<!-- paths:start -->", "<!-- paths:end -->"
    if start not in page:
        return
    byid = {g["id"]: g for g in groups}
    out, cols = [], []
    for f in fields:
        paths = [byid[i] for sub in f["groups"] for i in sub["paths"]]
        out.append({"id": f["id"], "title": f["title"], "paths": [
            {"id": g["id"], "title": g["title"], "blurb": g["blurb"], "level": g["level"],
             "outcome": g["outcome"], "prereqs": [[byid[q]["title"], q] for q in g["prereqs"]],
             "lessons": [[l["title"], l["id"]] for l in g["lessons"]]} for g in paths]})
        blocks = "".join(
            f'<div><b>{html.escape(g["title"])}</b>'
            + "".join(f'<a href="playground/#lesson/{l["id"]}">{html.escape(l["title"])}</a>' for l in g["lessons"])
            + "</div>" for g in paths)
        n = sum(len(g["lessons"]) for g in paths)
        count = f'{len(paths)} paths, {n} lessons' if len(paths) > 1 else f'{n} lesson' + ("s" if n > 1 else "")
        cols.append(f'<details{" open" if f["id"] == "start" else ""}><summary>{html.escape(f["title"])} '
                    f'<small>{count}</small></summary><div class="cols">{blocks}</div></details>')
    data = json.dumps(out, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")
    block = (start + "\n"
             f'    <script type="application/json" id="paths">{data}</script>\n'
             '    <details class="alllessons"><summary>All lessons as a list</summary>\n'
             '      ' + "".join(cols) + "\n"
             "    </details>\n    " + end)
    a, b = page.index(start), page.index(end) + len(end)
    index.write_text(page[:a] + block + page[b:])


if __name__ == "__main__":
    if sys.argv[1] == "--landing":
        landing(sys.argv[2], sys.argv[3])
        sys.exit()
    check_controls()
    copy_contents(sys.argv[1])
    lessons(sys.argv[2])
