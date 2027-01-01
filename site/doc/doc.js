/*
 * Live documents: a Markdown file whose ```galileo blocks and {= expression} values are live.
 *
 *   ?doc=ball        one of the site's own documents (the guide when nothing is asked for)
 *   ?src=https://…   a Markdown file on the web (a github.com address is turned into the raw file)
 *   #d=…             the whole document in the link (the format of share.js)
 *
 * The text is the document: every change runs it again from the top in a clean session, so
 * what the page shows never depends on the order in which a reader tried things.
 */
(function () {
  'use strict';
  const $ = id => document.getElementById(id);
  const source = $('source'), main = source.parentElement;
  const SAMPLES = ['write', 'ball', 'coin'];
  const MAX = 1e6; // characters in a document
  let name = 'document.md', dirty = false;
  const say = t => { $('status').textContent = t || ''; };
  // galileo.js shows and runs the document; this page opens, edits and saves it
  const doc = window.Galileo.document($('page'), { undo: false, onchange: t => { source.value = t; changed(); } });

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
    t = t.replace(/\r\n?/g, '\n').replace(/^\uFEFF/, '');
    name = opts.name || 'document.md';
    dirty = false;
    source.value = t;
    mark(opts.sample);
    say('');
    scrollTo(0, 0);
    await doc.open(t, opts.from);
    const at = opts.sample && location.hash && document.getElementById(location.hash.slice(1));
    if (at) at.scrollIntoView();
    document.title = (doc.title || name) + ' · Galileo';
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
    await open(await r.text(), { name: id + '.md', sample: id, from: location.origin + location.pathname });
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
    return openSample(SAMPLES.includes(q.get('doc')) ? q.get('doc') : 'write');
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
    dispatchEvent(new Event('resize')); // plots take the new width
  };
  source.addEventListener('input', () => {
    changed();
    doc.update(source.value);
  });
  $('download').onclick = () => {
    const a = document.createElement('a');
    a.href = URL.createObjectURL(new Blob([source.value], { type: 'text/markdown' }));
    a.download = /\.(md|markdown|txt)$/i.test(name) ? name : name + '.md';
    a.click();
    setTimeout(() => URL.revokeObjectURL(a.href), 1000);
    dirty = false;
  };
  $('copy').onclick = () => go(async () => {
    // a file on the web keeps its short address as long as nothing was changed
    const short = location.search && !dirty;
    const link = short ? location.href : location.origin + location.pathname + '#d=' + await window.GalileoShare.encode([source.value]);
    try { await navigator.clipboard.writeText(link); } catch (e) { throw new Error('Copying is not allowed here. The link is: ' + link); }
    say(short ? 'Link copied.' : link.length > 8000 ? 'Link copied. It is long, and some chat apps cut long links; sending the file is safer.' : 'Link copied. The document is in the link itself.');
  });
  addEventListener('beforeunload', ev => { if (dirty) ev.preventDefault(); });
  addEventListener('hashchange', () => { if (location.hash.startsWith('#d=') && leave()) go(start); });
  go(start);
})();
