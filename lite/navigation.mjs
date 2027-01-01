// Render the same header for static templates and generated pages, without client JS.
import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// What the site calls its console and its lessons, everywhere: the menu, page titles, headings
// and buttons. Static pages write {{try}} and {{courses}}.
export const NAMES = { try: 'Try Galileo', courses: 'Courses' };

export function navigationAssets(root) {
  return `<link rel="stylesheet" href="${root}navigation.css">
<script src="${root}search.js" defer></script>
<script src="${root}pages.js" defer></script>`;
}

export function navigation(root, section = '', tools = '') {
  // The one list behind the phone menu and the wide header, in order. Each page appears once:
  // the lists of commands, puzzles and papers are linked from their own section.
  const links = [
    [NAMES.try, root + 'playground/', 'playground'],
    [NAMES.courses, root + 'lessons/', 'lessons'],
    ['Live documents', root + 'doc/', 'doc'],
    ['Jupyter notebooks', root + 'lab/lab/index.html'],
    ['Reference', root + 'reference/', 'reference'],
    ['Puzzles and papers', root + 'puzzles-and-papers/', 'puzzles'],
    ['MCP', root + 'reference/ai.html', 'ai'],
  ];
  const link = ([label, href, key]) => {
    const current = key && key === section ? ' aria-current="page"' : '';
    return `<a href="${href}"${current}>${label}</a>`;
  };
  const primary = links.map(link).join('\n      ');
  const external = section === 'signin';
  const search = label => {
    const icon = `<svg viewBox="0 0 24 24" width="16" height="16" aria-hidden="true" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round"><circle cx="10.5" cy="10.5" r="6.5"/><path d="M15.5 15.5 21 21"/></svg>`;
    return external
      ? `<a class="find" href="${root}#search">${icon}${label}</a>`
      : `<button type="button" class="find" data-search title="Search lessons and commands (press /)">${icon}${label}</button>`;
  };
  const icon = `<svg viewBox="0 0 24 24" width="20" height="20" aria-hidden="true" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round"><path d="M4 7h16M4 12h16M4 17h16"/></svg>`;
  const menu = `<nav class="menu" id="menu" aria-label="Menu"${section === 'signin' ? '' : ' hidden'}>
    ${search('Search lessons and commands')}
    ${primary}
  </nav>`;
  return `<header class="site-header">
  <div class="site-row">
    <a class="brand" href="${root}"><img src="${root}logo.svg" alt="" width="30" height="30">Galileo</a>
    <nav class="links" aria-label="Main">
      ${primary}
      ${search('Search')}
    </nav>
    ${tools}
    ${section === 'signin'
      ? `<details><summary class="menu-btn" aria-label="Menu">${icon}</summary>${menu}</details>`
      : `<button type="button" class="menu-btn" id="menu-btn" aria-expanded="false" aria-controls="menu" aria-label="Menu">${icon}</button>`}
  </div>
  ${section === 'signin' ? '' : menu}
</header>`;
}

// The footer: what the menu does not have. note: a line of the page's own, before the links.
export function footer(note = '') {
  return `<footer>
  <div class="wrap">
    ${note ? note + '\n    ' : ''}<span>Galileo is made by Joris Esch. Free and open source, Apache 2.0.</span>
    <a href="https://github.com/cascala/galileo">Star it on GitHub</a>
    <a href="https://github.com/cascala/galileo#install">Command line</a>
    <a href="https://github.com/cascala/galileo/blob/master/CITATION.cff">How to cite it</a>
    <a href="https://bsky.app/profile/mathgalileo.bsky.social">Bluesky</a>
    <a href="https://www.threads.net/@mathgalileo">Threads</a>
  </div>
</footer>`;
}

export function renderStaticPages(out) {
  for (const section of ['home', 'playground', 'doc']) {
    const root = section === 'home' ? './' : '../';
    const file = join(out, section === 'home' ? '' : section, 'index.html');
    const html = readFileSync(file, 'utf8');
    const slot = /<header data-site-header>([\s\S]*?)<\/header>/;
    if (!slot.test(html)) throw new Error('Missing site header in ' + file);
    writeFileSync(file, html.replace('</head>', navigationAssets(root) + '\n</head>')
      .replace(slot, (_, tools) => navigation(root, section, tools.trim()))
      .replace(/<footer data-site-footer>([\s\S]*?)<\/footer>/, (_, note) => footer(note.trim()))
      .replace(/\{\{(try|courses)\}\}/g, (_, k) => NAMES[k]));
  }
}
