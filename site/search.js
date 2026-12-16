/* One search box over the lessons and the commands.
 * Any element with data-search opens it; so does "/" when no text field has focus.
 * The index (search.json, written by lite/pages.mjs) loads on first use. */
(function () {
  const base = new URL('.', document.currentScript.src).href; // the site root (search.js lives there)
  let index = null, loading = null, box = null, input = null, list = null, hits = [], sel = 0;

  const norm = s => s.toLowerCase().normalize('NFD').replace(/[̀-ͯ]/g, '');
  function load() {
    if (!loading) {
      loading = fetch(base + 'search.json').then(r => r.json()).then(j => {
        index = [
          ...j.commands.map(c => ({ kind: 'Command', title: c.n, sub: c.s, more: c.d, url: c.u, key: norm(c.n), blurb: norm(c.d), text: norm(c.n + ' ' + c.d) })),
          ...j.lessons.map(l => ({ kind: 'Lesson', title: l.t, sub: l.p, more: l.d, url: l.u, key: norm(l.t), blurb: norm(l.d), text: norm(l.t + ' ' + l.p + ' ' + l.k) })),
        ];
      });
    }
    return loading;
  }

  function score(item, words) {
    let s = 0;
    for (const w of words) {
      if (item.kind === 'Command' && item.key === w) s += 100;
      else if (item.kind === 'Command' && item.key.startsWith(w)) s += 30;
      const t = item.key.indexOf(w);
      if (t >= 0) s += t === 0 || item.key[t - 1] === ' ' ? 20 : 8;
      if (item.text.indexOf(w) < 0) return 0;
      // how often the word appears (up to 6 times), and whether the summary line has it
      let n = 0, k = -1;
      while (n < 6 && (k = item.text.indexOf(w, k + 1)) >= 0) n++;
      s += 2 * n + (item.blurb.includes(w) ? 6 : 0);
    }
    return s;
  }

  function search(q) {
    const words = norm(q).split(/\s+/).filter(Boolean);
    if (!words.length || !index) return [];
    const out = [];
    for (const it of index) { const s = score(it, words); if (s) out.push([s, it]); }
    out.sort((a, b) => b[0] - a[0] || a[1].title.length - b[1].title.length);
    return out.slice(0, 30).map(x => x[1]);
  }

  function el(tag, cls, text) {
    const e = document.createElement(tag);
    if (cls) e.className = cls;
    if (text !== undefined) e.textContent = text;
    return e;
  }

  function render() {
    list.replaceChildren();
    const q = input.value.trim();
    if (!q) { list.appendChild(el('li', 'gs-empty', 'Type a topic or a command: eigenvalues, pendulum, factor, Bode, integrate.')); return; }
    if (!index) { list.appendChild(el('li', 'gs-empty', 'Loading…')); return; }
    hits = search(q);
    if (!hits.length) { list.appendChild(el('li', 'gs-empty', 'Nothing found for “' + q + '”.')); return; }
    sel = Math.min(sel, hits.length - 1);
    hits.forEach((h, i) => {
      const li = el('li');
      const a = el('a');
      a.href = base + h.url;
      if (i === sel) a.className = 'on';
      const top = el('span', 'gs-top');
      top.append(el('b', '', h.title), el('small', 'gs-kind', h.kind));
      a.append(top, el('span', h.kind === 'Command' ? 'gs-sub gs-code' : 'gs-sub', h.sub));
      if (h.more) a.appendChild(el('span', 'gs-more', h.more));
      a.addEventListener('click', close);
      a.addEventListener('mousemove', () => { if (sel !== i) { sel = i; mark(); } });
      li.appendChild(a);
      list.appendChild(li);
    });
  }
  function mark() {
    [...list.querySelectorAll('a')].forEach((a, i) => a.classList.toggle('on', i === sel));
    const on = list.querySelector('a.on');
    if (on) on.scrollIntoView({ block: 'nearest' });
  }

  function build() {
    const style = el('style');
    style.textContent = `
.gs-back{position:fixed;inset:0;z-index:1000;background:rgba(10,16,34,.45);display:flex;justify-content:center;align-items:flex-start;padding:min(12vh,90px) 12px 12px}
.gs-back[hidden]{display:none}
.gs{width:min(640px,100%);max-height:calc(100vh - min(12vh,90px) - 24px);display:flex;flex-direction:column;background:var(--panel,#fff);color:var(--ink,#121a30);border:1px solid var(--line,#d6dce9);border-radius:14px;box-shadow:0 18px 50px rgba(0,0,0,.25);overflow:hidden;font:15px/1.45 system-ui,-apple-system,"Segoe UI",Roboto,sans-serif}
.gs-head{display:flex;align-items:center;gap:8px;padding:10px 12px;border-bottom:1px solid var(--line,#d6dce9)}
.gs-head input{flex:1;min-width:0;border:0;outline:0;background:transparent;color:inherit;font:inherit;font-size:17px;padding:6px 4px}
.gs-head button{border:1px solid var(--line,#d6dce9);background:transparent;color:inherit;border-radius:8px;padding:4px 10px;font:inherit;font-size:13px;cursor:pointer}
.gs ul{list-style:none;margin:0;padding:6px;overflow-y:auto}
.gs li a{display:block;padding:8px 10px;border-radius:9px;text-decoration:none;color:inherit}
.gs li a.on{background:color-mix(in srgb,var(--accent,var(--brass,#a95f00)) 12%,transparent)}
.gs-top{display:flex;justify-content:space-between;gap:10px;align-items:baseline}
.gs-top b{font-weight:600}
.gs-kind{color:var(--muted,var(--dim,#56617a));font-size:12px;text-transform:uppercase;letter-spacing:.06em}
.gs-sub,.gs-more{display:block;color:var(--muted,var(--dim,#56617a));font-size:13px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.gs-code{font-family:ui-monospace,Menlo,monospace}
.gs-empty{padding:14px 10px;color:var(--muted,var(--dim,#56617a))}
`;
    document.head.appendChild(style);
    box = el('div', 'gs-back');
    box.hidden = true;
    const panel = el('div', 'gs');
    panel.setAttribute('role', 'dialog');
    panel.setAttribute('aria-label', 'Search lessons and commands');
    const head = el('div', 'gs-head');
    input = el('input');
    input.type = 'search';
    input.placeholder = 'Search lessons and commands';
    input.setAttribute('aria-label', 'Search lessons and commands');
    input.autocomplete = 'off';
    input.spellcheck = false;
    const x = el('button', '', 'Esc');
    x.type = 'button';
    x.onclick = close;
    head.append(input, x);
    list = el('ul');
    panel.append(head, list);
    box.appendChild(panel);
    box.addEventListener('mousedown', e => { if (e.target === box) close(); });
    input.addEventListener('input', () => { sel = 0; render(); });
    input.addEventListener('keydown', e => {
      if (e.key === 'ArrowDown') { e.preventDefault(); sel = Math.min(sel + 1, hits.length - 1); mark(); }
      else if (e.key === 'ArrowUp') { e.preventDefault(); sel = Math.max(sel - 1, 0); mark(); }
      else if (e.key === 'Enter') { const a = list.querySelector('a.on'); if (a) { e.preventDefault(); close(); location.href = a.href; } }
      else if (e.key === 'Escape') { e.preventDefault(); close(); }
    });
    document.body.appendChild(box);
  }

  function open() {
    if (!box) build();
    box.hidden = false;
    input.value = '';
    sel = 0;
    render();
    input.focus();
    load().then(render).catch(() => { list.replaceChildren(el('li', 'gs-empty', 'The search index could not be loaded.')); });
  }
  function close() { if (box) box.hidden = true; }

  document.addEventListener('click', e => {
    const t = e.target.closest && e.target.closest('[data-search]');
    if (t) { e.preventDefault(); open(); }
  });
  document.addEventListener('keydown', e => {
    if (e.key !== '/' || e.metaKey || e.ctrlKey || e.altKey) return;
    const a = document.activeElement;
    if (a && (a.tagName === 'INPUT' || a.tagName === 'TEXTAREA' || a.isContentEditable)) return;
    e.preventDefault();
    open();
  });
  if (location.hash === '#search') open();
  window.addEventListener('hashchange', () => { if (location.hash === '#search') open(); });
  window.GalileoSearch = { open, close };
})();
