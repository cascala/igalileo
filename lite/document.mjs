// Text with math and Galileo results, as HTML: what the lesson pages (pages.mjs) and the daily
// puzzles' answers (daily.mjs) share. marked and katex come from lite/kernel/node_modules.
import { createRequire } from "node:module";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { esc } from "./frame.mjs";

const here = dirname(fileURLToPath(import.meta.url));
const require = createRequire(join(here, "kernel", "package.json"));
export const { marked } = require("marked");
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

// ---------- markdown with $...$ and $$...$$ math ----------
function tex(src, display) {
  try {
    return katex.renderToString(src, { displayMode: display, throwOnError: false, strict: false, output: "html" });
  } catch (e) {
    return `<code>${esc(src)}</code>`;
  }
}
// `values` holds the result of every `= expression` in the text: it goes into the page, marked so
// that galileo.js can work it out again after a change (.gd-val in a sentence, .gd-tex in math)
export function markdown(src, values = {}) {
  const math = [];
  const keep = (s) => `@@MATH${math.push(s) - 1}@@`;
  src = src.replace(/^```[^\n]*\n([\s\S]*?)\n```[ \t]*$/gm, (_, m) => keep({ block: m }));
  src = src.replace(/(`+)([\s\S]*?)\1/g, (m, ticks, code) => {
    const expr = ticks === "`" && /^=(?!=)/.test(code) ? code.slice(1).trim().replace(/\s*\n\s*/g, " ") : "";
    return keep(Object.hasOwn(values, expr) ? { expr } : { code: m });
  });
  src = src.replace(/\$\$([\s\S]+?)\$\$/g, (_, m) => keep({ tex: m, display: true }));
  src = src.replace(/\$((?:[^$\n]|\n(?!\s*\n))+?)\$/g, (_, m) => keep({ tex: m, display: false }));
  let html = marked.parse(src);
  html = html.replace(/@@MATH(\d+)@@/g, (_, i) => {
    const m = math[+i];
    if (m.block !== undefined) return "<pre>" + esc(m.block) + "</pre>";
    if (m.code) return marked.parseInline(m.code);
    if (m.expr) {
      const shown = values[m.expr];
      return `<span class="gd-val" data-expr="${esc(m.expr)}">${/^\$.*\$$/.test(shown) ? tex(shown.slice(1, -1), false) : esc(shown)}</span>`;
    }
    const inner = (show) => m.tex.replace(/@@MATH(\d+)@@/g, (_, k) => show(math[+k]));
    if (!/@@MATH\d+@@/.test(m.tex)) return tex(m.tex, m.display);
    return `<span class="gd-tex"${m.display ? ' data-display="1"' : ""} data-tex="${esc(inner((v) => (v.expr ? `\`= ${v.expr}\`` : v.code)))}">${
      tex(inner((v) => (v.expr ? values[v.expr].replace(/^\$|\$$/g, "") : v.code)), m.display)}</span>`;
  });
  return html;
}
// ---------- saved results ----------
export function outputs(res) {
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

// A live document (Markdown with ```galileo blocks) as a list of its parts: {text} or {code}
export function parts(text) {
  return text.split(/^```galileo[^\n]*\n([\s\S]*?)\n```[ \t]*$/m)
    .map((s, k) => (k % 2 ? { code: s } : { text: s.trim() })).filter((x) => x.code || x.text);
}
// One block with its result, as galileo.js takes it over (Galileo.document(el).adopt)
export const cell = (code, reply) => `<div class="cell"><pre class="code">${esc(code)}</pre><div class="bar"></div><div class="out">${outputs(reply)}</div></div>\n`;
