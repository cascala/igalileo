#!/usr/bin/env python3
"""Prepare the web site's content from examples/.

  python3 lite/prepare.py <contents-dir> <lessons.json>

* copies the notebooks to <contents-dir> for JupyterLite, with multi-line output
  data joined into strings (JupyterLite's table of contents expects strings);
* writes the playground's lessons (markdown and code cells) to <lessons.json>.
"""
import html
import json, os, pathlib, re, shutil, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
# the lessons live in the private repository cascala/galileo-content (GALILEO_CONTENT)
EXAMPLES = pathlib.Path(os.environ.get("GALILEO_CONTENT", ROOT.parent / "galileo-content")) / "examples"

GROUPS = [
    ("tours", "Tours", "Two quick tours: the language, and differential geometry with physics.",
     ["galileo-tour", "differential-geometry-tour"]),
    ("foundations", "Foundations",
     "Ten lessons: how Galileo works out answers, then arithmetic to calculus, differential equations and conic sections. Start here.", None),
    ("linear-algebra", "Linear algebra",
     "Nine lessons for a first course: vectors and matrices, elimination and LU, vector spaces, determinants, least squares and QR, eigenvalues, symmetric matrices and Cholesky, the SVD, and the matrix exponential with the Jordan form.", None),
    ("differential-equations", "Differential equations",
     "Eight lessons for a first course: slope fields and separable equations, linear equations, oscillations and resonance, Laplace transforms with switches and hammer blows, the phase plane, series solutions, Fourier series, and the heat and wave equations.", None),
    ("statistics", "Probability and statistics",
     "Eight lessons for a first course: describing data, probability by counting and simulation, discrete and continuous distributions, the central limit theorem, confidence intervals, hypothesis tests, and regression.", None),
    ("multivariable", "Multivariable calculus",
     "Seven lessons for Calculus III: contour maps, gradients, optimization and Lagrange multipliers, multiple integrals and the bell curve, vector fields, and the theorems of Green, Stokes and Gauss.", None),
    ("complex-analysis", "Complex analysis",
     "Eight lessons for a first course: pictures of complex functions, analytic functions, contour integrals, Cauchy's theorem, Taylor and Laurent series, residues, real integrals by residues, and conformal maps with the flow around a wing.", None),
    ("number-theory", "Number theory",
     "Primes, factoring large numbers, algebraic factoring and hunting for identities, modular arithmetic, the cryptography built on them, a lab that searches for new factoring algorithms, and the number field sieve.", None),
    ("graphs", "Graphs and networks",
     "Three lessons: Euler's bridges and tours, shortest routes, spanning trees, flows and matchings, then scheduling by coloring, PageRank, the rise of the Medici and random graphs.", None),
    ("random-processes", "Random processes",
     "Three lessons: Markov chains and the gambler's ruin, random walks and Brownian motion, then noisy differential equations, option prices and the phase transition of a magnet.", None),
    ("finance", "Finance and economics",
     "Sixteen lessons: supply and demand, growth and business cycles, interest and present value, the dividend discount model, bond duration and convexity, Brownian motion and Itô's lemma, convexity corrections, correlated prices with Cholesky, portfolios with value at risk, options and hedging, interest-rate models, credit risk, real market data, the econometrics of returns, games and auctions, and utility with the Kelly criterion.", None),
    ("pde", "Partial differential equations",
     "Three lessons: how a rod cools and why simulations can explode, waves on a guitar string and its overtones, then steady temperatures, soap films and membranes.", None),
    ("variations", "Calculus of variations",
     "Three lessons: the fastest slide and the cycloid, hanging chains and soap films, and the principle of least action from Newton's law to the chaotic double pendulum.", None),
    ("group-theory", "Group theory",
     "Eleven lessons: symmetry, cyclic groups, permutations and Lagrange's theorem, groups as objects, rings and finite fields, Galois theory and quaternions, counting with symmetry, polynomials over finite fields, ruler and compass, error-correcting codes, and matrix groups with SU(3) and the quark model.", None),
    ("chaos", "Chaos and fractals",
     "The logistic map, bifurcations, the Lorenz butterfly, the Mandelbrot set and Julia sets.", None),
    ("mechanics", "Mechanics",
     "Seven lessons for a first physics course: Newton's laws with units and air drag, energy and rockets, rotation and the spinning top, orbits and the three-body problem, Lagrangian and Hamiltonian mechanics with the double pendulum, and rotating frames with Foucault's pendulum.", None),
    ("waves", "Oscillations and waves",
     "Seven lessons: the harmonic oscillator and resonance, coupled oscillators and normal modes, strings and Fourier series, sound and the Fourier transform, dispersion and wave packets, interference and diffraction of light, and geometric optics with the rainbow.", None),
    ("power-systems", "Electric power systems",
     "Ten lessons: phasors and reactive power, three-phase systems, transformers and per unit, transmission lines, street cables with rooftop solar, power flow, faults, rotor-angle stability, frequency control with low inertia, and economic dispatch with nodal prices.", None),
    ("papers", "Reading research papers",
     "Recent papers built from the ground up: quantum gravity from the null cone (arXiv:2611.34924), from black hole entropy to causal diamonds, focusing and the clock states.", None),
    ("discovery", "Discovering physical laws",
     "Four lessons that find Kepler's and Newton's laws in planet data, then the term Einstein added for Mercury.", None),
    ("differential-geometry", "Differential geometry",
     "Seven lessons from curves to the Riemann tensor, drawn in interactive 3D.", None),
    ("general-relativity", "General relativity",
     "For the adventurous, after differential geometry: nine lessons from flat spacetime to black holes, gravitational waves and the age of the universe.", None),
]


def text(src):
    return "".join(src) if isinstance(src, list) else src


def copy_contents(dest):
    dest = pathlib.Path(dest)
    if dest.exists():
        shutil.rmtree(dest)
    for nb in sorted(EXAMPLES.rglob("*")):
        rel = nb.relative_to(EXAMPLES)
        if rel.parts[0] == "src" or nb.is_dir() or nb.name.startswith("."):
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


def lesson(path, lesson_id):
    nb = json.loads(path.read_text())
    cells, title = [], None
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
    title = title or lesson_id
    # "Differential geometry 1: Curves" -> "Curves"
    title = re.sub(r"^[A-Z][A-Za-z ]{2,40} \d+:\s*", "", title)
    return {"id": lesson_id, "title": title, "cells": cells}


def lessons(dest):
    groups = []
    for gid, gtitle, blurb, names in GROUPS:
        if names:
            items = [lesson(EXAMPLES / f"{n}.ipynb", n) for n in names]
        else:
            items = [lesson(p, f"{gid}/{p.stem}") for p in sorted((EXAMPLES / gid).glob("*.ipynb"))]
        groups.append({"id": gid, "title": gtitle, "blurb": blurb, "lessons": items})
    pathlib.Path(dest).write_text(json.dumps({"groups": groups}, ensure_ascii=False, separators=(",", ":")))
    landing(groups)


def landing(groups):
    """Writes the learning paths into the landing page: the data its star chart draws
    (one constellation per path, one star per lesson) and a plain list with a link per lesson."""
    index = ROOT / "site" / "index.html"
    page = index.read_text()
    start, end = "<!-- paths:start -->", "<!-- paths:end -->"
    if start not in page:
        return
    paths, cols = [], []
    for g in groups:
        if g["id"] == "tours" or not g["lessons"]:
            continue
        paths.append({"id": g["id"], "title": g["title"], "blurb": g["blurb"],
                      "lessons": [[l["title"], l["id"]] for l in g["lessons"]]})
        items = "".join(f'<a href="playground/#lesson/{l["id"]}">{html.escape(l["title"])}</a>' for l in g["lessons"])
        cols.append(f'<div><b>{html.escape(g["title"])}</b>{items}</div>')
    data = json.dumps(paths, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")
    block = (start + "\n"
             f'    <script type="application/json" id="paths">{data}</script>\n'
             '    <details class="alllessons"><summary>All lessons as a list</summary>\n'
             '      <div class="cols">' + "".join(cols) + "</div>\n"
             "    </details>\n    " + end)
    a, b = page.index(start), page.index(end) + len(end)
    index.write_text(page[:a] + block + page[b:])


if __name__ == "__main__":
    check_controls()
    copy_contents(sys.argv[1])
    lessons(sys.argv[2])
