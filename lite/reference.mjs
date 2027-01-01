// Renders the language reference from galileo (docs/language.md and docs/builtins.md) and
// the guide to using Galileo with an AI assistant (docs/ai.md) into pages of the web site:
// reference/index.html, reference/commands.html and reference/ai.html.
//
//   node lite/reference.mjs path/to/galileo path/to/_site
//
// marked comes from the kernel extension's node_modules (lite/kernel: npm ci).
import { readFileSync, writeFileSync, mkdirSync } from "node:fs";
import { createRequire } from "node:module";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { frame } from "./frame.mjs";

const here = dirname(fileURLToPath(import.meta.url));
const require = createRequire(join(here, "kernel", "package.json"));
const { marked } = require("marked");

const [engine, site] = process.argv.slice(2);
const ORIGIN = "https://cascala.github.io/igalileo/";
if (!engine || !site) {
  console.error("usage: node lite/reference.mjs path/to/galileo path/to/_site");
  process.exit(2);
}

const pages = [
  { src: "docs/language.md", out: "index.html", title: "Galileo language reference" },
  { src: "docs/builtins.md", out: "commands.html", title: "Galileo commands", nav: "Commands" },
  { src: "docs/ai.md", out: "ai.html", title: "Galileo with your AI assistant", nav: "AI", desc: "What to ask Galileo through an AI assistant, and how to ask it, with real examples." },
];
pages[0].nav = "Language";
const links = { "language.md": "./", "builtins.md": "commands.html", "ai.md": "ai.html" };

const slug = (s) => s.toLowerCase().replace(/<[^>]+>/g, "").replace(/[^\w\- ]+/g, "").trim().replace(/ /g, "-");
// marked 12: renderer methods take positional arguments
const renderer = {
  heading(text, depth) {
    const id = slug(text);
    return `<h${depth} id="${id}"><a class="anchor" href="#${id}">${text}</a></h${depth}>\n`;
  },
  link(href, title, text) {
    const [file, hash] = href.split("#");
    if (links[file] !== undefined) href = links[file] + (hash ? "#" + hash : "");
    const t = title ? ` title="${title}"` : "";
    return `<a href="${href}"${t}>${text}</a>`;
  },
};
marked.use({ renderer, gfm: true });


mkdirSync(join(site, "reference"), { recursive: true });
for (const p of pages) {
  const md = readFileSync(join(engine, p.src), "utf8").replace(/^<!--[\s\S]*?-->\s*/gm, "");
  // in transcripts, what you type stands out from what Galileo shows
  const body = marked.parse(md).replace(
    /<pre><code class="language-galileo">([\s\S]*?)<\/code><\/pre>/g,
    (_, code) =>
      '<pre class="transcript"><code>' +
      code.replace(/^((?:galileo&gt;|\.\.\.&gt;) ?)(.*)$/gm, '<span class="prompt">$1</span><span class="in">$2</span>') +
      "</code></pre>"
  );
  const tabs = pages
    .map((q) => `<a href="${links[q.src.split("/").pop()]}"${q === p ? ' class="here" aria-current="page"' : ""}>${q.nav}</a>`)
    .join("");
  const html = frame({
    title: p.title,
    description: p.desc || p.title + ": how to write mathematics in Galileo, with examples.",
    canonical: "reference/" + (p.out === "index.html" ? "" : p.out),
    origin: ORIGIN,
    root: "../",
    section: p.out === "ai.html" ? "ai" : "reference",
    body: `    <div class="eyebrow crumbs">Reference</div>
    <nav class="tabs" aria-label="Reference">${tabs}</nav>
${body}`,
    footer: `<span>${p.desc ? "This page" : "The reference"} is part of the <a href="https://github.com/cascala/galileo/tree/master/docs">Galileo engine</a>.</span>`,
  });
  writeFileSync(join(site, "reference", p.out), html);
  console.log(`reference/${p.out}: ${html.length} bytes`);
}
