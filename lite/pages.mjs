// Pages that search engines and readers without the engine can use:
//   lessons/<path>/<lesson>.html  every lesson as a plain page, with the results saved in it
//   lessons/index.html            all lessons, by field
//   search.json                   the index of site/search.js (lessons and commands)
//   sitemap.xml                   the main pages and every lesson page
//
//   node lite/pages.mjs path/to/galileo path/to/_site
//
// Reads _site/playground/lessons.json and _site/playground/saved/ (lite/prepare.py) and the
// engine's docs/builtins.md. marked and katex come from lite/kernel/node_modules.
import { readFileSync, writeFileSync, mkdirSync, existsSync } from "node:fs";
import { createRequire } from "node:module";
import { dirname, join, relative } from "node:path";
import { fileURLToPath } from "node:url";

const here = dirname(fileURLToPath(import.meta.url));
const require = createRequire(join(here, "kernel", "package.json"));
const { marked } = require("marked");
const katex = require("katex");
// A LaTeX result that KaTeX cannot typeset is shown as plain text instead of red source
function texOk(src) {
  try {
    katex.renderToString(src.trim().replace(/^\$\$?|\$\$?$/g, ""), { displayMode: true, throwOnError: true });
    return true;
  } catch (e) {
    return false;
  }
}

const [engine, site] = process.argv.slice(2);
if (!engine || !site) {
  console.error("usage: node lite/pages.mjs path/to/galileo path/to/_site");
  process.exit(2);
}
const ORIGIN = "https://cascala.github.io/igalileo/";
const data = JSON.parse(readFileSync(join(site, "playground", "lessons.json"), "utf8"));
const esc = (s) => String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");

// ---------- markdown with $...$ and $$...$$ math, as in the playground ----------
function tex(src, display) {
  try {
    return katex.renderToString(src, { displayMode: display, throwOnError: false, strict: false, output: "html" });
  } catch (e) {
    return `<code>${esc(src)}</code>`;
  }
}
function markdown(src) {
  const math = [];
  const keep = (s) => `@@MATH${math.push(s) - 1}@@`;
  src = src.replace(/^```[^\n]*\n([\s\S]*?)\n```[ \t]*$/gm, (_, m) => keep({ block: m }));
  src = src.replace(/(`+)([\s\S]*?)\1/g, (m) => keep({ code: m }));
  src = src.replace(/\$\$([\s\S]+?)\$\$/g, (_, m) => keep({ tex: m, display: true }));
  src = src.replace(/\$((?:[^$\n]|\n(?!\s*\n))+?)\$/g, (_, m) => keep({ tex: m, display: false }));
  let html = marked.parse(src);
  html = html.replace(/@@MATH(\d+)@@/g, (_, i) => {
    const m = math[+i];
    if (m.block !== undefined) return "<pre>" + esc(m.block) + "</pre>";
    if (m.code) return marked.parseInline(m.code);
    return tex(m.tex, m.display);
  });
  return html;
}
const plain = (md) =>
  md.replace(/\$\$[\s\S]+?\$\$/g, " ").replace(/\$[^$\n]+\$/g, " ").replace(/`[^`]*`/g, " ")
    .replace(/\[([^\]]*)\]\([^)]*\)/g, "$1").replace(/[#*_>|]/g, " ").replace(/\s+/g, " ").trim();

// ---------- saved results ----------
function outputs(res) {
  if (!res) return "";
  let out = "";
  for (const o of res.outputs || []) {
    if ("text" in o) { out += `<pre>${esc(o.text)}</pre>`; continue; }
    const d = o.data || {};
    if (o.notes) { out += `<div class="notes">${markdown((d["text/markdown"] || "").replace(/^> ?/gm, ""))}</div>`; continue; }
    if (d["image/svg+xml"]) out += `<div class="plot">${d["image/svg+xml"]}</div>`;
    else if (d["application/vnd.plotly.v1+json"]) out += `<p class="muted">An interactive plot: run the lesson to see it.</p>`;
    else if (d["text/latex"] && !d["text/markdown"] && d["text/plain"] && !texOk(d["text/latex"])) out += `<pre>${esc(d["text/plain"])}</pre>`;
    else if (d["text/markdown"] || d["text/latex"]) out += `<div class="math">${markdown(d["text/markdown"] || d["text/latex"])}</div>`;
    else out += `<pre>${esc(d["text/plain"] || "")}</pre>`;
  }
  if (res.error) out += `<div class="error">${esc(res.error.evalue)}</div>`;
  return out;
}

// ---------- page frame ----------
const css = `
:root{--bg:#eef1f7;--panel:#fff;--ink:#121a30;--muted:#56617a;--line:#d6dce9;--accent:#a95f00;--code-bg:#f6f8fc;color-scheme:light dark}
@media (prefers-color-scheme:dark){:root{--bg:#0a1022;--panel:#111a31;--ink:#e8ebf4;--muted:#98a2bb;--line:#232f4e;--accent:#f4ab3c;--code-bg:#0e1730}}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--ink);font:17px/1.65 system-ui,-apple-system,"Segoe UI",Roboto,sans-serif}
.wrap{max-width:860px;margin:0 auto;padding:0 18px}
header.top{display:flex;align-items:center;gap:10px;padding:14px 0;border-bottom:1px solid var(--line)}
header.top .brand{display:flex;align-items:center;gap:8px;font-weight:700;font-size:19px;color:var(--ink);text-decoration:none;flex:1}
header.top nav{display:flex;align-items:center;gap:14px}
header.top nav a{color:var(--muted);text-decoration:none}
header.top nav a.here{color:var(--ink);font-weight:600}
header.top .find{border:1px solid var(--line);background:var(--panel);color:var(--muted);border-radius:999px;padding:4px 12px;font:inherit;font-size:14px;cursor:pointer}
@media (max-width:520px){header.top nav .hide-sm{display:none}}
a{color:var(--accent)}
.crumbs{color:var(--muted);font-size:14px;margin:18px 0 0}
.crumbs a{color:var(--muted)}
.live{display:flex;flex-wrap:wrap;gap:10px;align-items:center;margin:14px 0 4px;padding:12px 14px;border:1px solid var(--line);border-radius:12px;background:var(--panel);font-size:15px}
.live .button{margin-left:auto}
.button{display:inline-block;background:var(--accent);color:#fff;border-radius:9px;padding:8px 14px;text-decoration:none;font-weight:600;font-size:15px}
@media (prefers-color-scheme:dark){.button{color:#1a1205}}
.button.ghost{background:transparent;color:var(--accent);border:1px solid var(--line)}
h1{font-size:30px;line-height:1.25;margin:22px 0 10px}
h2{font-size:23px;margin:30px 0 8px}
h3{font-size:19px}
code{font:14.5px ui-monospace,Menlo,monospace;background:var(--code-bg);padding:1px 4px;border-radius:4px}
.cell{margin:14px 0;border:1px solid var(--line);border-radius:12px;background:var(--panel);overflow:hidden}
.cell>pre.code{margin:0;padding:10px 12px;background:var(--code-bg);font:15px/1.45 ui-monospace,Menlo,monospace;white-space:pre-wrap;word-break:break-word}
.cell .out{padding:8px 12px 12px;overflow-x:auto}
.cell .out:empty{display:none}
.out pre{margin:0;font-size:14px;white-space:pre}
.out .notes{margin:6px 0 4px;padding:6px 12px;border-left:3px solid var(--line);color:var(--muted);font-size:15px}
.out .notes p{margin:.3em 0}
.out .plot svg{max-width:100%;height:auto;background:#fff;border-radius:6px}
.out .katex-display{margin:.3em 0;text-align:left}
.out .katex-display>.katex{text-align:left}
.out .error{color:#b3261e}
.katex-display{overflow-x:auto;overflow-y:hidden;padding:2px 0}
table{border-collapse:collapse}td,th{border:1px solid var(--line);padding:3px 8px}
.muted{color:var(--muted)}
.pager{display:flex;justify-content:space-between;gap:10px;flex-wrap:wrap;margin:30px 0}
footer{color:var(--muted);font-size:14px;border-top:1px solid var(--line);margin-top:30px;padding:16px 0 40px}
.field h2{margin-top:34px}
.path{margin:14px 0 18px}
.path h3{margin:0}
.path p{margin:2px 0 6px;color:var(--muted);font-size:15px}
.path ol{margin:0;padding-left:22px}
`;
function frame({ title, description, canonical, root, body, katexCss = true }) {
  return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<title>${esc(title)}</title>
<meta name="description" content="${esc(description)}">
<meta property="og:title" content="${esc(title)}">
<meta property="og:description" content="${esc(description)}">
<meta property="og:image" content="${ORIGIN}img/social.png">
<meta property="og:url" content="${ORIGIN}${canonical}">
<meta name="twitter:card" content="summary_large_image">
<link rel="canonical" href="${ORIGIN}${canonical}">
<link rel="icon" href="${root}logo.svg" type="image/svg+xml">
${katexCss ? `<link rel="stylesheet" href="${root}playground/vendor/katex/katex.min.css">` : ""}
<link rel="stylesheet" href="${root}lessons/lessons.css">
<script src="${root}search.js" defer></script>
</head>
<body>
<div class="wrap">
  <header class="top">
    <a class="brand" href="${root}"><img src="${root}logo.svg" alt="" width="30" height="30">Galileo</a>
    <nav>
      <a href="${root}playground/" class="hide-sm">Playground</a>
      <a href="${root}lessons/">Lessons</a>
      <a href="${root}reference/" class="hide-sm">Reference</a>
      <button type="button" class="find" data-search title="Search lessons and commands (/)">Search</button>
    </nav>
  </header>
  <main>
${body}
  </main>
  <footer>Galileo is free and open source (Apache 2.0). Every lesson runs in your browser in the <a href="${root}playground/#lessons">playground</a>.</footer>
</div>
</body>
</html>
`;
}

// ---------- lessons ----------
const groups = Object.fromEntries(data.groups.map((g) => [g.id, g]));
const lessonIds = new Set(data.groups.flatMap((g) => g.lessons.map((l) => l.id)));
const pageOf = (id) => `lessons/${id}.html`;
const written = [];
const searchLessons = [];

// a link in a lesson's text to another notebook becomes a link to that lesson's page
function fixLinks(html, id, root) {
  const dir = id.includes("/") ? id.slice(0, id.lastIndexOf("/") + 1) : "";
  return html.replace(/href="([^"]+)"/g, (m, href) => {
    if (/^(https?:|mailto:|#)/.test(href)) return /^https?:/.test(href) ? `href="${href}" rel="noopener"` : m;
    const path = new URL(href, "http://x/" + dir).pathname.slice(1);
    const nb = path.match(/^(.+)\.ipynb(#.*)?$/);
    if (nb && lessonIds.has(nb[1])) return `href="${root}${pageOf(nb[1])}"`;
    if (/README\.md$/i.test(path) || path.endsWith("/")) return `href="${root}lessons/"`;
    return m;
  });
}

for (const g of data.groups) {
  g.lessons.forEach((l, i) => {
    const depth = l.id.split("/").length; // lessons/<path>/<lesson>.html
    const root = "../".repeat(depth);
    let saved = [];
    const savedFile = join(site, "playground", "saved", l.id + ".json");
    if (existsSync(savedFile)) saved = JSON.parse(readFileSync(savedFile, "utf8"));
    let k = 0, body = "", intro = "", headings = [], bold = [];
    let first = true;
    for (const c of l.cells) {
      if (c.t === "md") {
        let html = markdown(c.s);
        html = fixLinks(html, l.id, root);
        if (first) {
          // the lesson's own title is the page's h1
          html = html.replace(/<h1[^>]*>[\s\S]*?<\/h1>/, "");
          first = false;
        }
        body += html;
        for (const m of c.s.matchAll(/^#{2,3}\s+(.+)$/gm)) headings.push(plain(m[1].replace(/`/g, "")));
        for (const m of c.s.matchAll(/\*\*([^*]{3,60})\*\*/g)) bold.push(plain(m[1]));
        if (!intro) {
          const p = c.s.split(/\n\s*\n/).map((x) => x.trim()).find((x) => x && !x.startsWith("#") && !x.startsWith("*Learning path") && !/^_?Learning path/.test(x) && !/^(\*\*|_)?Disclaimer/i.test(x) && !/^>/.test(x));
          if (p) intro = plain(p);
        }
      } else {
        body += `<div class="cell"><pre class="code">${esc(c.s)}</pre><div class="out">${outputs(saved[k])}</div></div>\n`;
        k++;
      }
    }
    const prev = g.lessons[i - 1], next = g.lessons[i + 1];
    const desc = (intro || g.outcome || l.title).slice(0, 200).replace(/\s\S*$/, "") + (intro.length > 200 ? "…" : "");
    const page = frame({
      title: `${l.title} · ${g.title} · Galileo`,
      description: desc,
      canonical: pageOf(l.id),
      root,
      body: `    <p class="crumbs"><a href="${root}lessons/">Lessons</a> · <a href="${root}lessons/#${g.id}">${esc(g.title)}</a>${g.lessons.length > 1 ? `, part ${i + 1} of ${g.lessons.length}` : ""}</p>
    <h1>${esc(l.title)}</h1>
    <div class="live"><span>Read it here with its results, or run it yourself and change any line.</span><a class="button" href="${root}playground/#lesson/${l.id}">Run this lesson</a></div>
    <article>
${body}
    </article>
    <nav class="pager">${prev ? `<a class="button ghost" href="${root}${pageOf(prev.id)}">← ${esc(prev.title)}</a>` : "<span></span>"}${next ? `<a class="button" href="${root}${pageOf(next.id)}">${esc(next.title)} →</a>` : ""}</nav>`,
    });
    const out = join(site, pageOf(l.id));
    mkdirSync(dirname(out), { recursive: true });
    writeFileSync(out, page);
    written.push(pageOf(l.id));
    const code = l.cells.filter((c) => c.t === "code").map((c) => c.s).join("\n");
    const cmds = [...new Set([...code.matchAll(/\b([a-z][a-z0-9]*)\(/g)].map((m) => m[1]))].join(" ");
    searchLessons.push({
      t: l.title,
      p: g.title + (g.lessons.length > 1 ? `, part ${i + 1}` : ""),
      d: intro.slice(0, 140),
      u: `playground/#lesson/${l.id}`,
      k: [headings.join(" · "), bold.join(" "), cmds, intro.slice(0, 400)].join(" "),
    });
  });
}

// lessons that moved: their old pages send readers on to the new ones (same list as site/progress.js)
const moved = [["foundations/03-what-galileo-can-solve", "what-galileo-can-solve"]];
["functions-and-graphs", "polynomials", "trigonometry", "complex-numbers", "calculus", "differential-equations", "geometry-and-conics"]
  .forEach((name, i) => moved.push([`foundations/${String(i + 4).padStart(2, "0")}-${name}`, `foundations/0${i + 3}-${name}`]));
for (const [from, to] of moved) {
  if (!written.includes(pageOf(to)) || written.includes(pageOf(from))) continue;
  const out = join(site, pageOf(from));
  const href = relative(dirname(out), join(site, pageOf(to)));
  mkdirSync(dirname(out), { recursive: true });
  writeFileSync(out, `<!doctype html><meta charset="utf-8"><title>Moved</title><link rel="canonical" href="${href}"><meta http-equiv="refresh" content="0; url=${href}"><p>This lesson moved: <a href="${href}">open it here</a>.</p>\n`);
}

// all lessons, by field
let index = `    <h1>Lessons</h1>
    <p>${data.groups.length} paths and ${written.length} lessons. Each lesson runs in your browser: open it in the <a href="../playground/#lessons">playground</a> to run every line and change it, or read it here with the results it was published with.</p>\n`;
for (const f of data.fields) {
  index += `    <section class="field"><h2>${esc(f.title)}</h2>\n`;
  for (const sub of f.groups) {
    if (sub.title) index += `      <h3 class="muted">${esc(sub.title)}</h3>\n`;
    for (const id of sub.paths) {
      const g = groups[id];
      index += `      <div class="path" id="${esc(g.id)}"><h3>${esc(g.title)}</h3><p>${g.level ? esc(g.level) + ". " : ""}${esc(g.outcome || g.blurb || "")}</p><ol>${g.lessons
        .map((l) => `<li><a href="../${pageOf(l.id)}">${esc(l.title)}</a></li>`).join("")}</ol></div>\n`;
    }
  }
  index += "    </section>\n";
}
mkdirSync(join(site, "lessons"), { recursive: true });
writeFileSync(join(site, "lessons", "lessons.css"), css);
writeFileSync(join(site, "lessons", "index.html"), frame({
  title: "Lessons · Galileo",
  description: "Interactive lessons in mathematics, physics, chemistry, engineering and finance, run in your browser with Galileo.",
  canonical: "lessons/",
  root: "../",
  body: index,
  katexCss: false,
}));

// ---------- commands, from the engine's reference ----------
const slug = (s) => s.toLowerCase().replace(/<[^>]+>/g, "").replace(/[^\w\- ]+/g, "").trim().replace(/ /g, "-");
const commands = [];
const ref = readFileSync(join(engine, "docs", "builtins.md"), "utf8").split(/^### /m).slice(1);
for (const part of ref) {
  const lines = part.split("\n");
  const name = lines[0].trim();
  const sig = (part.match(/^`([^`\n]+)`/m) || [, ""])[1];
  const para = part.split(/\n\s*\n/).slice(1).map((p) => p.trim()).find((p) => p && !p.startsWith("`") && !p.startsWith("Example") && !p.startsWith("#"));
  const first = para ? plain(para).split(/(?<=[.!?])\s/)[0] : "";
  commands.push({ n: name, s: sig, d: first.slice(0, 160), u: `reference/commands.html#${slug(marked.parseInline(name))}` });
}
writeFileSync(join(site, "search.json"), JSON.stringify({ lessons: searchLessons, commands }));

// ---------- sitemap ----------
const urls = ["", "playground/", "reference/", "reference/commands.html", "reference/ai.html", "embed/", "lessons/", ...written];
writeFileSync(join(site, "sitemap.xml"), `<?xml version="1.0" encoding="UTF-8"?>
<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">
${[...new Set(urls)].map((u) => `  <url><loc>${ORIGIN}${u}</loc></url>`).join("\n")}
</urlset>
`);
console.log(`lessons: ${written.length} pages; search: ${searchLessons.length} lessons, ${commands.length} commands; sitemap: ${new Set(urls).size} pages`);
