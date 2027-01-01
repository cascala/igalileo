// Pages that search engines and readers without the engine can use:
//   lessons/<path>/<lesson>.html  every lesson as a plain page, with the results saved in it
//   lessons/index.html            all lessons, by field (site/lessons/index.js adds the learner's progress)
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
import { frame as pageFrame } from "./frame.mjs";
import { NAMES } from "./navigation.mjs";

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

// ---------- markdown with $...$ and $$...$$ math ----------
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
    if (d["audio/wav"]) out += `${d["text/plain"].length <= 200 ? `<pre>${esc(d["text/plain"])}</pre>` : ""}<audio controls preload="none" src="data:audio/wav;base64,${d["audio/wav"]}"></audio>`;
    else if (d["image/svg+xml"]) out += `<div class="plot">${d["image/svg+xml"]}</div>`;
    else if (d["application/vnd.plotly.v1+json"]) out += `<p class="muted">An interactive plot: press Run all to see it.</p>`;
    else if (d["text/latex"] && !d["text/markdown"] && d["text/plain"] && !texOk(d["text/latex"])) out += `<pre>${esc(d["text/plain"])}</pre>`;
    else if (d["text/markdown"] || d["text/latex"]) out += `<div class="math">${markdown(d["text/markdown"] || d["text/latex"])}</div>`;
    else out += `<pre>${esc(d["text/plain"] || "")}</pre>`;
  }
  if (res.error) out += `<div class="error">${esc(res.error.evalue)}</div>`;
  return out;
}

// ---------- page frame (lite/frame.mjs, styles in site/pages.css) ----------
function frame({ katexCss = true, scripts = "", root, ...rest }) {
  const head = katexCss ? `<link rel="stylesheet" href="${root}playground/vendor/katex/katex.min.css">\n` + scripts : "";
  return pageFrame({ ...rest, root, head, origin: ORIGIN });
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

// hidden paths get pages too, for links that exist already, but no list, search or sitemap names them
for (const g of data.groups.concat(data.hidden || [])) {
  const hidden = !data.groups.includes(g);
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
    // data files the lesson reads, from the notebooks' folder 
    const folder = l.id.includes("/") ? l.id.slice(0, l.id.lastIndexOf("/") + 1) : "";
    const files = l.files ? ` data-files="${esc(JSON.stringify(l.files.map((name) => ({ name, url: `${root}lab/files/${folder}${name}` }))))}"` : "";
    const page = frame({
      scripts: `${hidden ? '<meta name="robots" content="noindex">\n' : ""}<script src="${root}embed/galileo.js" defer></script>\n<script src="${root}progress.js" defer></script>\n<script src="${root}lessons/live.js" defer></script>\n`,
      title: `${l.title} · ${g.title} · Galileo`,
      description: desc,
      canonical: pageOf(l.id),
      root,
      section: "lessons",
      body: `    <div class="eyebrow crumbs"><a href="${root}lessons/">${NAMES.courses}</a> · ${hidden ? esc(g.title) : `<a href="${root}lessons/#${g.id}">${esc(g.title)}</a>`}${g.lessons.length > 1 ? `, part ${i + 1} of ${g.lessons.length}` : ""}</div>
    <h1>${esc(l.title)}</h1>
    <div class="live"><span>Change any line of code, and the results follow.</span><span class="live-tools"><button type="button" class="button ghost" id="run-all">Run all</button>${hidden ? "" : `<a class="button ghost" href="${root}lab/lab/index.html?path=${encodeURIComponent(l.id + ".ipynb")}">Open as notebook</a>`}</span></div>
    <article id="lesson" data-id="${esc(l.id)}"${files}>
${body}
    </article>
    <button type="button" class="lesson-done" id="lesson-done"></button>
    <nav class="pager">${prev ? `<a class="button ghost" href="${root}${pageOf(prev.id)}">← ${esc(prev.title)}</a>` : "<span></span>"}${next ? `<a class="button" href="${root}${pageOf(next.id)}">${esc(next.title)} →</a>` : ""}</nav>`,
    });
    const out = join(site, pageOf(l.id));
    mkdirSync(dirname(out), { recursive: true });
    writeFileSync(out, page);
    if (hidden) return;
    written.push(pageOf(l.id));
    const code = l.cells.filter((c) => c.t === "code").map((c) => c.s).join("\n");
    const cmds = [...new Set([...code.matchAll(/\b([a-z][a-z0-9]*)\(/g)].map((m) => m[1]))].join(" ");
    searchLessons.push({
      t: l.title,
      p: g.title + (g.lessons.length > 1 ? `, part ${i + 1}` : ""),
      d: intro.slice(0, 140),
      u: pageOf(l.id),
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

// all lessons, by field: fields fold open to paths, and paths to lessons
const count = (n, w) => `${n} ${w}${n === 1 ? "" : "s"}`;
function pathBlock(g) {
  const n = g.lessons.length;
  const needs = g.prereqs.length
    ? `Needs ${g.prereqs.map((q) => `<span class="q" data-path="${esc(q)}">${esc(groups[q].title)}</span>`).join(", ")}`
    : "No prerequisites";
  return `      <details class="path" id="${esc(g.id)}" data-prereqs="${esc(g.prereqs.join(" "))}">
        <summary><strong>${esc(g.title)}</strong>${g.outcome ? `<p>${esc(g.outcome)}</p>` : ""}
          <span class="path-meta">${g.level ? `<span class="level">${esc(g.level)}</span>` : ""}<span class="count">${count(n, "lesson")}</span><span class="prereq"><span>${needs}</span></span></span></summary>
        ${g.blurb ? markdown(g.blurb) : ""}
        <ol>${g.lessons.map((l) => `<li><a href="../${pageOf(l.id)}" data-lesson="${esc(l.id)}">${esc(l.title)}</a></li>`).join("")}</ol>
      </details>\n`;
}
let index = `    <h1>${NAMES.courses}</h1>
    <p>${data.groups.length} paths and ${written.length} lessons. Every lesson runs in your browser: read it, change any line, and the results follow.</p>
    <div id="courses">\n`;
for (const f of data.fields) {
  const paths = f.groups.flatMap((sub) => sub.paths.map((id) => groups[id]));
  const n = paths.reduce((k, g) => k + g.lessons.length, 0);
  index += `    <details class="field" id="field-${esc(f.id)}"${f.id === "start" ? " open" : ""}><summary><h2>${esc(f.title)}</h2><span class="count">${paths.length > 1 ? count(paths.length, "path") + ", " : ""}${count(n, "lesson")}</span></summary>\n`;
  for (const sub of f.groups) {
    if (sub.title) index += `      <h3 class="muted">${esc(sub.title)}</h3>\n`;
    for (const id of sub.paths) index += pathBlock(groups[id]);
  }
  index += "    </details>\n";
}
index += `    </div>
    <p class="muted progress-note">Mark a lesson as done at its end, and it is ticked here. Progress is kept in this browser. <a href="#" id="progress-save">Save progress to a file</a> or <a href="#" id="progress-load">load progress from a file</a> to carry it to another device.</p>
    <input type="file" id="progress-file" accept=".json,application/json" hidden>
    <p id="progress-status" class="muted" role="status"></p>\n`;
mkdirSync(join(site, "lessons"), { recursive: true });
writeFileSync(join(site, "lessons", "index.html"), frame({
  title: `${NAMES.courses} · Galileo`,
  description: "Interactive lessons in mathematics, physics, chemistry, engineering and finance, run in your browser with Galileo.",
  canonical: "lessons/",
  root: "../",
  section: "lessons",
  body: index,
  scripts: `<script src="../progress.js" defer></script>\n<script src="index.js" defer></script>\n`,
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
const urls = ["", "playground/", "reference/", "reference/commands.html", "reference/ai.html", "doc/", "lessons/", ...written];
writeFileSync(join(site, "sitemap.xml"), `<?xml version="1.0" encoding="UTF-8"?>
<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">
${[...new Set(urls)].map((u) => `  <url><loc>${ORIGIN}${u}</loc></url>`).join("\n")}
</urlset>
`);
console.log(`lessons: ${written.length} pages; search: ${searchLessons.length} lessons, ${commands.length} commands; sitemap: ${new Set(urls).size} pages`);
