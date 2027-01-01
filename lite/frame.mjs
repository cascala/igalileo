import { navigation, navigationAssets } from './navigation.mjs';
// The frame of the site's reading pages (the language reference, the lessons index and every
// lesson page): the landing page's header, menu and footer around the page's text, with an
// "On this page" list beside it on wide screens. Styles: site/pages.css, menu: site/pages.js.
export const esc = (s) => String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");

const slug = (s) => s.toLowerCase().replace(/<[^>]+>/g, "").replace(/&[a-z]+;/g, "").replace(/[^\w\- ]+/g, "").trim().replace(/\s+/g, "-");

// Gives every h2 an id (keeping one it has) and lists them, for "On this page".
function contents(body) {
  const toc = [];
  const used = new Set();
  body = body.replace(/<h2([^>]*)>([\s\S]*?)<\/h2>/g, (m, attrs, inner) => {
    let id = (attrs.match(/\bid="([^"]+)"/) || [])[1];
    if (!id) {
      id = slug(inner) || "section";
      while (used.has(id)) id += "-";
      attrs += ` id="${id}"`;
    }
    used.add(id);
    toc.push([id, inner.replace(/<[^>]+>/g, "").trim()]);
    return `<h2${attrs}>${inner}</h2>`;
  });
  return { body, toc };
}

// section: "lessons" or "reference", to mark where the reader is in the header
export function frame({ title, description, canonical, origin, root, body, head = "", section = "", footer = "" }) {
  const { body: text, toc } = contents(body);
  const aside = toc.length >= 3
    ? `<aside class="toc" aria-label="On this page"><span class="eyebrow">On this page</span>${toc.map(([id, t]) => `<a href="#${id}">${t}</a>`).join("")}</aside>`
    : `<aside class="toc" aria-hidden="true"></aside>`;
  return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<title>${esc(title)}</title>
<meta name="description" content="${esc(description)}">
<meta property="og:title" content="${esc(title)}">
<meta property="og:description" content="${esc(description)}">
<meta property="og:image" content="${origin}img/social.png">
<meta property="og:url" content="${origin}${canonical}">
<meta name="twitter:card" content="summary_large_image">
<link rel="canonical" href="${origin}${canonical}">
<link rel="icon" href="${root}logo.svg" type="image/svg+xml">
<link rel="preload" href="${root}fonts/newsreader-latin-wght-normal.woff2" as="font" type="font/woff2" crossorigin>
<link rel="preload" href="${root}fonts/ibm-plex-sans-latin-400-normal.woff2" as="font" type="font/woff2" crossorigin>
${head}<link rel="stylesheet" href="${root}pages.css">
${navigationAssets(root)}
</head>
<body>
${navigation(root, section)}
<div class="wrap doc">
  <main>
${text}
  </main>
  ${aside}
</div>
<footer>
  <div class="wrap">
    ${footer ? footer + "\n    " : ""}<span>Free and open source, Apache 2.0.</span>
    <a href="${root}reference/">Language reference</a>
    <a href="${root}reference/commands.html">All commands</a>
    <a href="${root}lessons/">All lessons</a>
    <a href="${root}doc/">Galileo documents</a>
    <a href="${root}embed/">Galileo in your own page</a>
    <a href="${root}reference/ai.html">Galileo with your AI assistant</a>
    <a href="https://github.com/cascala/galileo">Engine source</a>
  </div>
</footer>
</body>
</html>
`;
}
