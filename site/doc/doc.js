/*
 * Galileo documents: a Markdown file whose ```galileo blocks and {= expression} values are live.
 *
 *   ?doc=ball        one of the samples
 *   ?src=https://…   a Markdown file on the web (a github.com address is turned into the raw file)
 *   #d=…             the whole document in the link (the format of share.js)
 *
 * The text is the document: every change runs it again from the top in a clean session, so
 * what the page shows never depends on the order in which a reader tried things.
 */
(function () {
  'use strict';
  const $ = id => document.getElementById(id);
  const page = $('page'), source = $('source'), main = source.parentElement;
  const SAMPLES = ['ball', 'coin', 'write'];
  const MAX = 1e6; // characters in a document
  let text = '', from = null, name = 'document.md', dirty = false;
  let items = [], settings = {};

  const el = (tag, cls, t) => {
    const e = document.createElement(tag);
    if (cls) e.className = cls;
    if (t !== undefined) e.textContent = t;
    return e;
  };
  const escape = s => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
  const say = t => { $('status').textContent = t || ''; };

  // ---------- Markdown ----------
  const typeset = (src, display) => window.katex.renderToString(src, { displayMode: display, throwOnError: false });
  // a link or picture of the document; addresses are taken from where the file came from
  function address(href, kinds) {
    if (/^#/.test(href)) return href;
    try {
      const u = new URL(href, from || undefined);
      return kinds.includes(u.protocol) ? u.href : null;
    } catch (e) { return null; }
  }
  let md = null;
  function parser() {
    if (md) return md;
    md = new window.marked.Marked({
      renderer: {
        html: h => /^\s*<!--/.test(h) ? '' : escape(h),
        link(href, title, body) {
          const to = address(href, ['https:', 'http:', 'mailto:']);
          return to ? `<a href="${escape(to)}"${title ? ` title="${escape(title)}"` : ''} rel="noopener">${body}</a>` : body;
        },
        image(href, title, alt) {
          const to = address(href, ['https:', 'data:']);
          return to ? `<img src="${escape(to)}" alt="${escape(alt)}" loading="lazy">` : escape(alt);
        },
      },
      extensions: [
        { name: 'value', level: 'inline', start: s => s.indexOf('{='),
          tokenizer(s) {
            const m = /^\{=([^\n]*)/.exec(s);
            if (!m) return;
            // up to the brace that closes it: the expression may hold lists in braces
            let depth = 1, i = 2;
            for (; i < m[0].length && depth; i++) depth += m[0][i] === '{' ? 1 : m[0][i] === '}' ? -1 : 0;
            if (depth) return;
            return { type: 'value', raw: s.slice(0, i), expr: s.slice(2, i - 1).trim() };
          },
          renderer: t => `<span class="gd-val wait" data-expr="${escape(t.expr)}">…</span>` },
        { name: 'mathblock', level: 'block', start: s => s.match(/^\$\$/m)?.index,
          tokenizer(s) {
            const m = /^\$\$([\s\S]+?)\$\$[ \t]*(?:\n|$)/.exec(s);
            if (m) return { type: 'mathblock', raw: m[0], tex: m[1] };
          },
          renderer: t => typeset(t.tex, true) },
        { name: 'math', level: 'inline', start: s => s.indexOf('$'),
          tokenizer(s) {
            const m = /^\$\$([^$]+)\$\$/.exec(s) || /^\$(?![\s$])((?:\\.|[^$\\])*?[^\s\\$])\$(?!\d)/.exec(s);
            if (m) return { type: 'math', raw: m[0], tex: m[1], display: m[0].startsWith('$$') };
          },
          renderer: t => typeset(t.tex, t.display) },
      ],
    });
    return md;
  }

  // title and explain from the lines between --- and --- at the top
  function frontMatter(src) {
    const m = /^---\n([\s\S]*?)\n---[ \t]*(?:\n|$)/.exec(src);
    const out = {};
    if (m) for (const line of m[1].split('\n')) {
      const kv = /^(\w+):\s*(.*?)\s*$/.exec(line);
      if (kv) out[kv[1]] = kv[2].replace(/^(["'])(.*)\1$/, '$2');
    }
    return { settings: out, skip: m ? m[0].length : 0 };
  }

  // ---------- the page ----------
  function grow(t) {
    t.style.height = 'auto';
    t.style.height = t.scrollHeight + 'px';
  }

  // a ```galileo block; `at` is where its code starts in the text
  function makeBlock(token, at) {
    const box = el('div', 'galileo-cell');
    const ta = el('textarea');
    ta.value = token.text;
    ta.rows = 1;
    ta.spellcheck = false;
    ta.autocapitalize = 'off';
    ta.setAttribute('aria-label', 'Galileo code');
    const out = el('div', 'gg-out');
    out.setAttribute('aria-live', 'polite');
    box.append(ta);
    if (/\bhide\b/.test(token.lang)) {
      box.classList.add('gd-hide');
      const b = el('button', 'gd-code', 'Show code');
      b.type = 'button';
      b.onclick = () => {
        b.textContent = box.classList.toggle('gd-open') ? 'Hide code' : 'Show code';
        grow(ta);
      };
      box.append(out, b);
    } else box.append(out);
    const item = { kind: 'block', code: token.text, at, out };
    if (at < 0) ta.readOnly = true;
    ta.addEventListener('input', () => {
      grow(ta);
      // put the new code into the text, and move the blocks after it along
      const by = ta.value.length - item.code.length;
      text = text.slice(0, item.at) + ta.value + text.slice(item.at + item.code.length);
      for (const o of items) if (o.kind === 'block' && o.at > item.at) o.at += by;
      item.code = ta.value;
      source.value = text;
      changed();
      later(run, 500);
    });
    ta.addEventListener('keydown', ev => {
      if (ev.key === 'Enter' && (ev.shiftKey || ev.ctrlKey || ev.metaKey)) { ev.preventDefault(); later(run, 0); }
    });
    items.push(item);
    return box;
  }

  async function show() {
    await window.Galileo.libraries();
    const head = frontMatter(text);
    settings = head.settings;
    const tokens = parser().lexer(text.slice(head.skip));
    items = [];
    const parts = [];
    let cursor = head.skip;
    let plain = [];
    const flush = () => {
      if (!plain.length) return;
      plain.links = tokens.links;
      const t = document.createElement('template');
      t.innerHTML = parser().parser(plain);
      for (const v of t.content.querySelectorAll('.gd-val')) items.push({ kind: 'value', expr: v.dataset.expr, out: v });
      parts.push(t.content);
      plain = [];
    };
    for (const token of tokens) {
      const start = text.indexOf(token.raw, cursor);
      if (start >= 0) cursor = start + token.raw.length;
      if (token.type === 'code' && /^galileo\b/.test(token.lang || '')) {
        flush();
        const code = start < 0 ? -1 : token.raw.indexOf(token.text, token.raw.indexOf('\n') + 1);
        parts.push(makeBlock(token, code < 0 ? -1 : start + code));
      } else plain.push(token);
    }
    flush();
    page.replaceChildren(...parts);
    for (const t of page.querySelectorAll('textarea')) grow(t);
    const h1 = page.querySelector('h1');
    document.title = (settings.title || (h1 && h1.textContent) || name) + ' · Galileo';
  }

  // ---------- running ----------
  let timer = null, turn = 0;
  function later(f, ms) {
    clearTimeout(timer);
    timer = setTimeout(() => Promise.resolve(f()).catch(e => say(e.message)), ms);
  }

  const failed = reply => reply.error && (reply.error.ename === 'SyntaxError' ? 'Syntax error: ' : 'Error: ') + reply.error.evalue.replace(/^parse error: /, '');
  function showValue(span, reply) {
    const out = (reply.outputs || []).find(o => !o.notes && (o.data || 'text' in o));
    span.classList.remove('wait');
    span.classList.toggle('bad', !!reply.error || !out);
    span.title = failed(reply) || span.dataset.expr;
    if (reply.error || !out) { span.textContent = '{= ' + span.dataset.expr + '}'; return; }
    const d = out.data || { 'text/plain': out.text.trim() }, plain = d['text/plain'] || '';
    const latex = (d['text/latex'] || '').trim().replace(/^\$\$?|\$\$?$/g, '');
    if (/^".*"$/.test(plain)) span.textContent = plain.slice(1, -1);
    else if (!latex || /^-?[\d.]+$/.test(plain)) span.textContent = plain;
    else {
      try { span.innerHTML = window.katex.renderToString(latex, { throwOnError: true }); } catch (e) { span.textContent = plain; }
    }
  }

  async function run() {
    const mine = ++turn;
    const G = window.Galileo;
    const current = () => mine === turn;
    for (const it of items) it.out.classList.add(it.kind === 'value' ? 'wait' : 'stale');
    $('stop').hidden = false;
    say(run.before ? '' : 'Starting Galileo…');
    try {
      await G.reset();
      const explain = /^(off|brief|teach)$/.test(settings.explain) ? settings.explain : 'off';
      await G.run(`explain = "${explain}";`);
      run.before = true;
      if (current()) say('');
      // values whose names are not set yet wait for the end of the document
      const waiting = [];
      const known = new Set();
      const ahead = new Set(items.flatMap(it => it.kind === 'block' ? assigned(it.code) : []));
      for (const it of items) {
        if (!current()) return;
        if (it.kind === 'value') {
          if (names(it.expr).some(n => ahead.has(n) && !known.has(n))) { waiting.push(it); continue; }
          const r = await G.run(it.expr);
          if (current()) showValue(it.out, r);
          continue;
        }
        for (const n of assigned(it.code)) known.add(n);
        const box = el('div');
        if (it.code.trim()) await G.render(await G.run(it.code), box);
        if (!current()) return;
        it.out.replaceChildren(...box.childNodes);
        it.out.classList.remove('stale');
      }
      for (const it of waiting) {
        const r = await G.run(it.expr);
        if (!current()) return;
        showValue(it.out, r);
      }
    } catch (e) {
      if (!current()) return;
      if (e.message !== 'stopped') G.restart();
      say(e.message === 'stopped' ? 'Stopped. Change something to run the document again.' : 'Galileo stopped unexpectedly (' + e.message + '). Change something to run the document again.');
    } finally {
      if (current()) $('stop').hidden = true;
    }
  }

  // the names a block sets at the start of a line: x = …, f(x) := …, [a, b] = …
  function assigned(code) {
    const out = [];
    for (const m of code.matchAll(/(?:^|[;\n])\s*([A-Za-z_]\w*)(?:\([^()\n]*\)\s*:=|\s*=(?!=))/g)) out.push(m[1]);
    for (const m of code.matchAll(/(?:^|[;\n])\s*\[([\w\s,]+)\]\s*=(?!=)/g)) out.push(...m[1].split(/[\s,]+/).filter(Boolean));
    return out;
  }
  const names = expr => expr.replace(/"[^"]*"/g, '').match(/[A-Za-z_]\w*/g) || [];

  // ---------- opening and saving ----------
  function changed() {
    dirty = true;
    if (location.search || location.hash) history.replaceState(null, '', location.pathname);
    mark(null);
  }
  function mark(sample) {
    for (const a of document.querySelectorAll('[data-sample]')) {
      if (a.dataset.sample === sample) a.setAttribute('aria-current', 'page'); else a.removeAttribute('aria-current');
    }
  }
  async function open(t, opts) {
    if (t.length > MAX) throw new Error('This file is too long for a document.');
    text = t.replace(/\r\n?/g, '\n').replace(/^\uFEFF/, '');
    from = opts.from || null;
    name = opts.name || 'document.md';
    dirty = false;
    source.value = text;
    mark(opts.sample);
    say('');
    await show();
    scrollTo(0, 0);
    await run();
  }
  // github.com/a/b/blob/main/file.md is a page about the file; the file itself is on raw.githubusercontent.com
  function rawAddress(u) {
    const url = new URL(u);
    if (url.protocol !== 'https:') throw new Error('The address has to start with https://');
    const m = url.hostname === 'github.com' && /^\/([^/]+)\/([^/]+)\/(?:blob|raw)\/(.+)$/.exec(url.pathname);
    if (m) return `https://raw.githubusercontent.com/${m[1]}/${m[2]}/${m[3]}`;
    url.hash = '';
    return url.href;
  }
  async function openAddress(u) {
    const raw = rawAddress(u);
    say('Opening ' + raw + ' …');
    let t;
    try {
      const r = await fetch(raw, { credentials: 'omit', referrerPolicy: 'no-referrer' });
      if (!r.ok) throw new Error(r.status === 404 ? 'there is no file there' : 'the site answered ' + r.status);
      t = await r.text();
    } catch (e) {
      const why = e instanceof TypeError ? 'the site could not be reached, or does not let other pages read its files' : e.message;
      throw new Error(`Could not open ${raw}: ${why}.`);
    }
    await open(t, { from: raw, name: decodeURIComponent(raw.split(/[?#]/)[0].split('/').pop()) || undefined });
  }
  async function openSample(id) {
    const r = await fetch(`samples/${id}.md`);
    if (!r.ok) throw new Error('This sample could not be loaded.');
    await open(await r.text(), { name: id + '.md', sample: id });
  }
  const leave = () => !dirty || confirm('Your changes to this document are not saved. Open another one?');

  async function start() {
    const q = new URLSearchParams(location.search);
    if (location.hash.startsWith('#d=')) {
      const got = await window.GalileoShare.decode(location.hash.slice(3));
      if (got.entries && got.entries.length) return open(got.entries[0], {});
      throw new Error(got.error === 'cut' ? 'This link was cut short on the way, so the document is incomplete. Ask for it again.' : 'This link does not hold a document.');
    }
    if (q.get('src')) return openAddress(q.get('src'));
    return openSample(SAMPLES.includes(q.get('doc')) ? q.get('doc') : 'ball');
  }
  const go = f => Promise.resolve().then(f).catch(e => say(e.message));

  $('open').onclick = () => { if (leave()) $('file').click(); };
  const openFile = f => go(async () => {
    const t = await f.text();
    history.replaceState(null, '', location.pathname);
    await open(t, { name: f.name });
  });
  $('file').onchange = () => { if ($('file').files[0]) openFile($('file').files[0]); $('file').value = ''; };
  addEventListener('dragover', ev => ev.preventDefault());
  addEventListener('drop', ev => {
    ev.preventDefault();
    if (ev.dataTransfer.files[0] && leave()) openFile(ev.dataTransfer.files[0]);
  });
  $('open-link').onclick = () => { $('link-form').hidden = !$('link-form').hidden; if (!$('link-form').hidden) $('url').focus(); };
  $('link-form').onsubmit = ev => {
    ev.preventDefault();
    const u = $('url').value.trim();
    if (!u || !leave()) return;
    go(async () => {
      await openAddress(u);
      history.replaceState(null, '', location.pathname + '?src=' + encodeURIComponent(u));
      $('link-form').hidden = true;
    });
  };
  for (const a of document.querySelectorAll('[data-sample]')) {
    a.onclick = ev => {
      if (ev.metaKey || ev.ctrlKey || ev.shiftKey) return;
      ev.preventDefault();
      if (!leave()) return;
      history.replaceState(null, '', a.getAttribute('href'));
      go(() => openSample(a.dataset.sample));
    };
  }
  $('edit').onclick = () => {
    const on = source.hidden;
    source.hidden = !on;
    main.classList.toggle('editing', on);
    $('edit').setAttribute('aria-pressed', String(on));
    for (const t of page.querySelectorAll('textarea')) grow(t);
    dispatchEvent(new Event('resize')); // plots take the new width
  };
  source.addEventListener('input', () => {
    text = source.value;
    changed();
    later(async () => { await show(); await run(); }, 600);
  });
  $('stop').onclick = () => window.Galileo.restart();
  $('download').onclick = () => {
    const a = el('a');
    a.href = URL.createObjectURL(new Blob([text], { type: 'text/markdown' }));
    a.download = /\.(md|markdown|txt)$/i.test(name) ? name : name + '.md';
    a.click();
    setTimeout(() => URL.revokeObjectURL(a.href), 1000);
    dirty = false;
  };
  $('copy').onclick = () => go(async () => {
    // a file on the web keeps its short address as long as nothing was changed
    const short = location.search && !dirty;
    const link = short ? location.href : location.origin + location.pathname + '#d=' + await window.GalileoShare.encode([text]);
    try { await navigator.clipboard.writeText(link); } catch (e) { throw new Error('Copying is not allowed here. The link is: ' + link); }
    say(short ? 'Link copied.' : link.length > 8000 ? 'Link copied. It is long, and some chat apps cut long links; sending the file is safer.' : 'Link copied. The document is in the link itself.');
  });
  addEventListener('beforeunload', ev => { if (dirty) ev.preventDefault(); });
  addEventListener('resize', () => { for (const t of page.querySelectorAll('textarea')) grow(t); });
  addEventListener('hashchange', () => { if (location.hash.startsWith('#d=') && leave()) go(start); });
  go(start);
})();
