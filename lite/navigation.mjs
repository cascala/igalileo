// Render the same header for static templates and generated pages, without client JS.
import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

export function navigationAssets(root) {
  return `<link rel="stylesheet" href="${root}navigation.css">
<script src="${root}search.js" defer></script>
<script src="${root}pages.js" defer></script>`;
}

export function navigation(root, section = '', tools = '') {
  const playground = section === 'playground';
  const links = [
    ['Playground', playground ? '#' : root + 'playground/', 'repl'],
    ['Lessons', playground || section === 'home' ? '#lessons' : root + '#lessons', 'lessons'],
    ['Reference', root + 'reference/', 'reference'],
    ['Notebooks', root + 'lab/lab/index.html'],
    ['Café', root + 'cafe/', 'cafe'],
    ['GitHub', 'https://github.com/cascala/galileo'],
  ];
  const more = [
    ['All lessons as a list', root + 'lessons/'],
    ['All commands', root + 'reference/commands.html'],
    ['Puzzles and papers', root + 'puzzles-and-papers/'],
    ['Daily puzzles', root + 'daily/'],
    ['Classic papers', root + 'papers/'],
    ['Galileo in your own page', root + 'embed/'],
    ['AI assistants and MCP', root + 'reference/ai.html'],
  ];
  const link = ([label, href, key]) => {
    const route = playground && href.startsWith('#') ? ` data-nav="${key}"` : '';
    const current = key && key === section ? ' aria-current="page"' : '';
    return `<a href="${href}"${route}${current}>${label}</a>`;
  };
  const primary = links.map(link).join('\n      ');
  const external = section === 'cafe' || section === 'signin';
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
    ${more.map(link).join('\n    ')}
  </nav>`;
  return `<header class="site-header">
  <div class="site-row">
    <a class="brand" href="${root}"><img src="${section === 'cafe' ? '/' : root}logo.svg" alt="" width="30" height="30">Galileo</a>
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

export function renderStaticPages(out) {
  for (const section of ['home', 'playground', 'embed', 'v2']) {
    const root = section === 'home' ? './' : '../';
    const file = join(out, section === 'home' ? '' : section, 'index.html');
    const html = readFileSync(file, 'utf8');
    const slot = /<header data-site-header>([\s\S]*?)<\/header>/;
    if (!slot.test(html)) throw new Error('Missing site header in ' + file);
    writeFileSync(file, html.replace('</head>', navigationAssets(root) + '\n</head>')
      .replace(slot, (_, tools) => navigation(root, section, tools.trim())));
  }
}
