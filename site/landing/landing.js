/* The landing page. The console and every result on the page come from the Galileo engine
 * (WebAssembly, in a worker) running in the visitor's browser. Until it has loaded, the page
 * shows the same results as worked out when the site was built (baked.js, from lite/landing.mjs).
 */
(() => {
'use strict';
const { demos: DEMOS, baked: BAKED } = window.GALILEO_LANDING || { demos: null, baked: {} };
if (!DEMOS) return;
const FIELDS = (() => { try { return JSON.parse(document.getElementById('paths').textContent); } catch (e) { return []; } })();
const PATHS = FIELDS.flatMap(f => f.paths);
const reduce = matchMedia('(prefers-reduced-motion: reduce)').matches;
// when the visitor asked to save data, the engine waits for the first tap; on a phone it starts
// once the console scrolls into view (it is below the fold there)
const saveData = !!(navigator.connection && navigator.connection.saveData);
const phone = matchMedia('(max-width: 720px)').matches;
const $ = s => document.querySelector(s);
const el = (tag, cls, txt) => { const e = document.createElement(tag); if (cls) e.className = cls; if (txt != null) e.textContent = txt; return e; };

/* ---------- the engine ---------- */
const WORKER = `
  const enc = new TextEncoder(), dec = new TextDecoder();
  let e = null;
  const buf = b => { const p = e.galileo_alloc(b.length); new Uint8Array(e.memory.buffer, p, b.length).set(b); return p; };
  const text = n => dec.decode(new Uint8Array(e.memory.buffer, e.galileo_reply_ptr(), n));
  self.onmessage = async ev => {
    const { id, op, code, module } = ev.data;
    try {
      if (op === 'init') {
        e = (await WebAssembly.instantiate(module, {})).exports;
        const w = crypto.getRandomValues(new Uint32Array(2));
        e.galileo_seed((BigInt(w[0]) << 32n) | BigInt(w[1]));
        self.postMessage({ id, reply: '{}' }); return;
      }
      if (op === 'reset') { e.galileo_reset(); self.postMessage({ id, reply: '{}' }); return; }
      const b = enc.encode(code);
      self.postMessage({ id, reply: text(e.galileo_execute(buf(b), b.length)) });
    } catch (err) { self.postMessage({ id, crash: String(err) }); }
  };`;
const LIMIT_MS = 12000;
let module = null, worker = null, ready = false, seq = 0, queue = Promise.resolve();
const pending = new Map();
const session = [];            // every line the console has run, in order: what a share link replays

function spawn() {
  worker = new Worker(URL.createObjectURL(new Blob([WORKER], { type: 'text/javascript' })));
  worker.onmessage = ev => { const p = pending.get(ev.data.id); if (p) { pending.delete(ev.data.id); p(ev.data); } };
  return call({ op: 'init', module });
}
function call(msg, limit) {
  return new Promise(resolve => {
    const id = ++seq;
    let timer = null;
    pending.set(id, d => { clearTimeout(timer); resolve(d); });
    if (limit) timer = setTimeout(async () => {
      // too long: stop it, start a fresh engine and give it back the earlier lines
      pending.delete(id); worker.terminate();
      await spawn();
      for (const code of session) await call({ op: 'execute', code });
      resolve({ crash: 'Stopped after ' + (limit / 1000) + ' seconds. The playground lets longer jobs run.' });
    }, limit);
    worker.postMessage({ id, ...msg });
  });
}
function run(code, opts = {}) {
  const job = queue.then(async () => {
    const t = performance.now();
    const d = await call({ op: 'execute', code }, LIMIT_MS);
    const ms = performance.now() - t;
    if (d.crash) return { reply: { outputs: [], error: d.crash }, ms, stopped: true };
    if (opts.keep) session.push(code);
    try { return { reply: JSON.parse(d.reply), ms }; } catch (e) { return { reply: { outputs: [], error: String(e) }, ms }; }
  });
  queue = job.catch(() => {});
  return job;
}
const resetEngine = () => { const job = queue.then(() => call({ op: 'reset' })); queue = job.catch(() => {}); return job; };

function setEngine(state, short, long, where) {
  const b = $('#engine'); b.dataset.state = state;
  $('#engine-txt').innerHTML = short + '<span class="txt-long">' + long + '</span>';
  if (where) $('#where').textContent = where;
}

// ---------- copying results ----------
// A result is shown typeset, but copies as the Galileo text it came from, so it pastes back in.
const COPY_ICON = '<svg viewBox="0 0 24 24" width="16" height="16" aria-hidden="true" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><rect x="9" y="9" width="12" height="12" rx="2"/><path d="M5 15H4a2 2 0 0 1-2-2V4a2 2 0 0 1 2-2h9a2 2 0 0 1 2 2v1"/></svg>';
const DONE_ICON = '<svg viewBox="0 0 24 24" width="16" height="16" aria-hidden="true" fill="none" stroke="currentColor" stroke-width="2.4" stroke-linecap="round" stroke-linejoin="round"><path d="M4 12.5l5 5L20 6.5"/></svg>';
async function copyText(text) {
  try { await navigator.clipboard.writeText(text); return true; } catch (e) { /* fall back below */ }
  const ta = document.createElement('textarea');
  ta.value = text;
  ta.style.cssText = 'position:fixed;left:-9999px;top:0';
  document.body.appendChild(ta);
  ta.select();
  let ok = false;
  try { ok = document.execCommand('copy'); } catch (e) { /* nothing more to try */ }
  ta.remove();
  return ok;
}
function copyable(node, plain) {
  if (!plain) return node;
  const wrap = el('div', 'result');
  wrap.dataset.plain = plain;
  const b = el('button', 'copy');
  b.type = 'button';
  b.title = 'Copy';
  b.setAttribute('aria-label', 'Copy result');
  b.innerHTML = COPY_ICON;
  b.onclick = async ev => {
    ev.stopPropagation();
    if (!await copyText(plain)) { toast('Copying is not allowed here.'); return; }
    b.innerHTML = DONE_ICON;
    b.classList.add('done');
    clearTimeout(b._t);
    b._t = setTimeout(() => { b.innerHTML = COPY_ICON; b.classList.remove('done'); }, 1400);
  };
  wrap.append(node, b);
  return wrap;
}
// Selecting and copying by hand: every result the selection touches copies whole, as its text.
function copyResults(ev) {
  const sel = getSelection();
  if (!sel || !sel.rangeCount || sel.isCollapsed) return;
  const range = sel.getRangeAt(0).cloneRange();
  const resultOf = n => (n.nodeType === 1 ? n : n.parentElement)?.closest('.result[data-plain]');
  const a = resultOf(range.startContainer), z = resultOf(range.endContainer);
  if (!a && !z && ![...document.querySelectorAll('.result[data-plain]')].some(r => range.intersectsNode(r))) return;
  if (a) range.setStartBefore(a);
  if (z) range.setEndAfter(z);
  const box = document.createElement('div');
  box.style.cssText = 'position:fixed;left:-9999px;top:0;white-space:normal';
  box.appendChild(range.cloneContents());
  box.querySelectorAll('.result[data-plain]').forEach(r => r.replaceWith(el('pre', '', r.dataset.plain)));
  box.querySelectorAll('.copy').forEach(b => b.remove());
  document.body.appendChild(box);
  const text = box.innerText.replace(/\n{3,}/g, '\n\n').trim();
  box.remove();
  ev.clipboardData.setData('text/plain', text);
  ev.preventDefault();
}

document.addEventListener('copy', copyResults);

/* ---------- showing a reply ---------- */
function mathml(latex) {
  if (!window.katex || !latex) return null;
  try {
    const box = el('div', 'math');
    box.innerHTML = katex.renderToString(latex.replace(/^\$\$|\$\$$/g, ''), { output: 'mathml', throwOnError: true });
    return box;
  } catch (e) { return null; }
}
const noteText = d => (d['text/plain'] || '').split('\n').map(l => l.replace(/^\/\/ ?/, '')).join('\n').split(/\n\s*\n/).map(s => s.trim()).filter(Boolean);
function render(reply, notes) {
  const box = el('div', 'out'); const all = [];
  for (const o of reply.outputs || []) {
    if (o.notes) { all.push(...noteText(o.data || {})); continue; }
    if (o.text != null) { box.append(el('pre', null, o.text)); continue; }
    const d = o.data || {};
    if (d['image/svg+xml']) {
      const img = el('img', 'plot'); img.alt = 'Plot';
      img.src = 'data:image/svg+xml;charset=utf-8,' + encodeURIComponent(d['image/svg+xml']);
      box.append(img); continue;
    }
    box.append(copyable(mathml(d['text/latex']) || el('pre', null, d['text/plain'] || ''), d['text/plain']));
  }
  if (reply.error) box.append(el('div', 'err', reply.error));
  if (notes === 'first' && all.length) box.append(el('div', 'note', all[0]));
  box.notes = all;
  return box;
}
const baked = key => BAKED[key] || { outputs: [], error: null };

/* a link that opens these lines in the playground */
function playLink(lines, label) {
  const a = el('a', null, label || 'Open in playground');
  a.href = 'playground/';
  GalileoShare.link('playground/', lines).then(u => { a.href = u; });
  return a;
}
function meta(ms, lines) {
  const m = el('div', 'meta');
  const s = el('span');
  if (ms == null) s.textContent = 'worked out by Galileo';
  else s.innerHTML = '<span class="ok">●</span> ' + (ms < 1 ? '<1' : Math.round(ms)) + ' ms on this device';
  m.append(s);
  if (lines) m.append(playLink(lines));
  return m;
}

/* ---------- messages ---------- */
function toast(msg, ms) {
  const t = $('#toast'); t.textContent = msg; t.hidden = false;
  clearTimeout(toast.timer); toast.timer = setTimeout(() => { t.hidden = true; }, ms || 3200);
}

/* ---------- the console ---------- */
const log = $('#log');
function cell(code, reply, ms, note, lines) {
  const c = el('div', 'cell');
  c.append(el('div', 'in', code), render(reply, note ? 'first' : null), meta(ms, lines));
  return c;
}
function addCell(node) {
  log.append(node);
  while (log.children.length > 40) log.firstChild.remove();
  log.scrollTop = log.scrollHeight;
  return node;
}
const heroNote = code => !!(DEMOS.hero.find(h => h.code === code) || {}).note;
// at rest: the first examples, as worked out when the site was built
const FIRST = 3;
const firstCells = DEMOS.hero.slice(0, FIRST).map(h => addCell(cell(h.code, baked(h.code), null, h.note, [h.code])));
log.scrollTop = 0;

let userTook = false, demoIdx = FIRST, typing = null, typingCode = null;
async function submit(code, fromUser) {
  code = code.trim(); if (!code) return;
  if (fromUser) { userTook = true; clearTimeout(typing); typingCode = null; }
  const waiting = ready ? null : addCell(cell(code, { outputs: [{ text: 'Starting the engine…' }] }, null, false, null));
  if (!(await start())) {
    const fail = cell(code, { outputs: [], error: 'The engine could not start in this browser.' }, null, false, [code]);
    waiting ? waiting.replaceWith(fail) : addCell(fail); return;
  }
  const { reply, ms, stopped } = await run(code, { keep: true });
  const lines = stopped ? [code] : session.slice();
  const done = cell(code, reply, ms, fromUser ? true : heroNote(code), lines);
  waiting ? waiting.replaceWith(done) : addCell(done);
  log.scrollTop = log.scrollHeight;
  shareBtn.disabled = !session.length;
}
$('#ask').addEventListener('submit', ev => {
  ev.preventDefault();
  const q = $('#q');
  // Run while an example is being typed runs that whole example; Run on an empty line runs
  // the example the line shows, so the button always does something
  const v = typingCode || q.value.trim() || q.placeholder;
  q.value = ''; submit(v, true);
});
$('#q').addEventListener('focus', () => {
  // the visitor takes over: a half-typed example becomes theirs to finish or change
  if (typingCode) $('#q').value = typingCode;
  userTook = true; clearTimeout(typing); typingCode = null; start();
});
for (const [label, code] of DEMOS.chips) {
  const b = el('button', 'chip', label); b.type = 'button'; b.title = code;
  b.addEventListener('click', () => { $('#q').value = ''; submit(code, true); });
  $('#chips').append(b);
}
$('#chips').append(el('span', 'spacer'));
const shareWrap = el('span', 'share-wrap');
const shareBtn = el('button', 'chip share', 'Share'); shareBtn.type = 'button'; shareBtn.disabled = true;
shareBtn.title = 'Share this session as a link or a file';
shareBtn.setAttribute('aria-haspopup', 'true'); shareBtn.setAttribute('aria-expanded', 'false');
const shareMenu = el('span', 'share-menu'); shareMenu.hidden = true;
const menuItem = (label, hint, fn) => {
  const b = el('button', null, label); b.type = 'button'; b.append(el('small', null, hint));
  b.addEventListener('click', () => { openMenu(false); fn(); });
  shareMenu.append(b);
};
const openMenu = open => { shareMenu.hidden = !open; shareBtn.setAttribute('aria-expanded', String(open)); };
shareWrap.append(shareBtn, shareMenu);
$('#chips').append(shareWrap);
shareBtn.addEventListener('click', () => { if (session.length) openMenu(shareMenu.hidden); });
document.addEventListener('pointerdown', ev => { if (!shareWrap.contains(ev.target)) openMenu(false); });
document.addEventListener('keydown', ev => { if (ev.key === 'Escape') openMenu(false); });
menuItem('Copy a link', 'Replays this session in the playground. Best for short ones.', async () => {
  const url = await GalileoShare.link(new URL('playground/', location.href).href, session);
  const n = session.length === 1 ? 'this line' : 'all ' + session.length + ' lines';
  const long = url.length > GalileoShare.LONG ? ' It is a long link, and some apps cut those short: a file is safer.' : '';
  try {
    await navigator.clipboard.writeText(url);
    toast('Link copied. It replays ' + n + ' in the playground.' + long, long ? 6500 : 3200);
  } catch (e) {
    $('#sharebox-msg').textContent = 'Copy this link. It replays ' + n + ' in the playground.' + long;
    const box = $('#sharebox'), inp = $('#sharebox-url'); inp.value = url; box.hidden = false; inp.focus(); inp.select();
    const close = ev => { if (!box.contains(ev.target)) { box.hidden = true; document.removeEventListener('pointerdown', close); } };
    setTimeout(() => document.addEventListener('pointerdown', close), 0);
  }
});
menuItem('Save as a file', 'Any length. Send it as an attachment; it opens in the playground.', async () => {
  if (await GalileoShare.save(session) === 'saved') toast('Saved a session file. Whoever gets it drops it on the playground to replay it.', 5200);
});
function typeNext() {
  if (userTook || reduce || demoIdx >= DEMOS.hero.length) return;
  const code = DEMOS.hero[demoIdx++].code; const q = $('#q'); let i = 0;
  typingCode = code;
  const step = () => {
    if (userTook) return;
    q.value = code.slice(0, ++i);
    if (i < code.length) typing = setTimeout(step, 34 + Math.random() * 36);
    else typing = setTimeout(async () => { if (userTook) return; q.value = ''; typingCode = null; await submit(code, false); typing = setTimeout(typeNext, 3400); }, 420);
  };
  typing = setTimeout(step, 500);
}

/* ---------- checkable ---------- */
const STEPS = ['Integrate', 'Differentiate the answer', 'Check'];
const roundCells = DEMOS.round.map((code, i) => {
  const wrap = el('div'); wrap.append(el('div', 'step', STEPS[i] || ''));
  const c = cell(code, baked(code), null, false, DEMOS.round.slice(0, i + 1));
  wrap.append(c); $('#round').append(wrap);
  return c;
});
const WHY = {
  '0.1 + 0.2 == 3/10': 'A decimal you type is the number you wrote, so this is simply true.',
  'sqrt(8)': 'Roots stay roots until you ask for digits with eval.',
  '2^127 - 1': 'Whole numbers keep every digit, however large.',
  '1/3 + 1/6': 'Fractions stay fractions.'
};
const factCells = DEMOS.facts.map(code => {
  const f = el('div', 'fact');
  f.append(el('div', 'in', code), render(baked(code)), meta(null, [code]), el('p', 'why', WHY[code] || ''));
  $('#facts').append(f);
  return f;
});

/* ---------- explained ---------- */
const LVL = {
  off: 'Only the answer. Right for scripts, data work and assistants that want clean output.',
  brief: 'The default: one line on the method used, under the answer.',
  teach: 'Step by step, the way a teacher would write it on the board.'
};
let lvl = 'teach';
function showExplain(level, reply, ms) {
  const r = $('#reader'); r.textContent = '';
  const out = render(reply);
  const n = el('div', 'notes'); for (const p of out.notes) n.append(el('p', null, p));
  r.append(el('div', 'in mono', DEMOS.explain), out, meta(ms, ['explain = "' + level + '"', DEMOS.explain]), n);
}
async function setLvl(v, live) {
  lvl = v;
  for (const b of document.querySelectorAll('.seg button')) b.setAttribute('aria-pressed', String(b.dataset.lvl === v));
  $('#lvl-desc').textContent = LVL[v];
  showExplain(v, baked('explain:' + v), null);
  // live only while the console is untouched, so a visitor's own session is never changed
  if (!live || userTook || session.length || !(await start())) return;
  await run('explain = "' + v + '"');
  const { reply, ms } = await run(DEMOS.explain);
  await run('explain = "brief"');
  if (lvl === v && !reply.error) showExplain(v, reply, ms);
}
for (const b of document.querySelectorAll('.seg button')) b.addEventListener('click', () => setLvl(b.dataset.lvl, true));
setLvl('teach', false);

/* ---------- Galileo's sketches of Jupiter's moons, as dividers ---------- */
const NIGHTS = [[-34, -20, 18], [14, 30, 44], [-42, -26], [-16, 22, 36, 52], [-48, 12, 28], [-30, -10, 24, 40]];
document.querySelectorAll('svg[data-night]').forEach(svg => {
  let s = '<circle cx="60" cy="7" r="4.6" fill="none" stroke="currentColor" stroke-width="1.3"/>';
  for (const x of NIGHTS[+svg.dataset.night % NIGHTS.length]) {
    const cx = 60 + x;
    s += '<path d="M' + (cx - 3) + ' 7h6M' + cx + ' 4v6M' + (cx - 2.1) + ' 4.9l4.2 4.2M' + (cx + 2.1) + ' 4.9l-4.2 4.2" stroke="currentColor" stroke-width="1.1" stroke-linecap="round"/>';
  }
  svg.innerHTML = s;
});

/* ---------- the star chart of learning paths ---------- */
function rng(seed) { let h = 2166136261; for (const ch of seed) h = Math.imul(h ^ ch.charCodeAt(0), 16777619); return () => { h += 0x6D2B79F5; let t = h; t = Math.imul(t ^ t >>> 15, t | 1); t ^= t + Math.imul(t ^ t >>> 7, t | 61); return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }
const SHORT = { 'Partial differential equations': 'PDEs', 'Calculus of variations': 'Variations', 'Probability and statistics': 'Statistics', 'Reading research papers': 'Research papers', 'Discovering physical laws': 'Discovering laws', 'Differential equations': 'Diff. equations', 'Differential geometry': 'Diff. geometry', 'Oscillations and waves': 'Waves', 'Multivariable calculus': 'Multivariable', 'Graphs and networks': 'Graphs' };
let current = 'tour', atlasW = 0;
function drawAtlas() {
  const host = $('#atlas'); const W = Math.max(280, host.clientWidth - 16);
  if (W === atlasW) return; atlasW = W;
  const cols = W < 520 ? 3 : W < 760 ? 4 : 5;
  const cw = W / cols, ch = Math.max(118, cw * 0.78), band = 34;
  // one band per field: its name, then its paths in rows of `cols`, basic to advanced
  const cells = [], heads = []; let top = 0;
  FIELDS.forEach(f => {
    heads.push([f.title, top]); top += band;
    f.paths.forEach((g, k) => cells.push([g, k % cols, top + Math.floor(k / cols) * ch]));
    top += Math.ceil(f.paths.length / cols) * ch;
  });
  const H = top;
  const ns = 'http://www.w3.org/2000/svg';
  const svg = document.createElementNS(ns, 'svg');
  svg.setAttribute('viewBox', '0 0 ' + W + ' ' + H); svg.setAttribute('width', W); svg.setAttribute('height', H);
  const bg = rng('sky'); let dots = '';
  for (let i = 0; i < Math.round(W * H / 2600); i++) dots += '<circle cx="' + (bg() * W).toFixed(1) + '" cy="' + (bg() * H).toFixed(1) + '" r="' + (bg() * .9 + .3).toFixed(2) + '" fill="currentColor" opacity="' + (bg() * .35 + .1).toFixed(2) + '"/>';
  const esc = t => t.replace(/&/g, '&amp;').replace(/</g, '&lt;');
  svg.innerHTML = '<g style="color:var(--dim)">' + dots + '</g>' + heads.map(([t, y], i) =>
    (i ? '<line class="fieldrule" x1="12" x2="' + (W - 12) + '" y1="' + (y + 4) + '" y2="' + (y + 4) + '"/>' : '') +
    '<text class="field" x="14" y="' + (y + 25) + '">' + esc(t.toUpperCase()) + '</text>').join('');
  cells.forEach(([g, col, yTop]) => {
    const r = rng(g.id);
    const x0 = col * cw + cw * .14, y0 = yTop + ch * .12, w = cw * .72, h = ch * .58;
    const n = g.lessons.length; const pts = [];
    let x = x0 + r() * w * .3, y = y0 + h * (.25 + r() * .5);
    for (let k = 0; k < n; k++) {
      pts.push([x, y]);
      x = Math.min(x0 + w, Math.max(x0, x + (w / Math.max(2, n)) * (0.6 + r() * .9)));
      y = Math.min(y0 + h, Math.max(y0, y + (r() - .5) * h * .7));
    }
    const grp = document.createElementNS(ns, 'g');
    grp.setAttribute('class', 'c' + (g.id === current ? ' on' : ''));
    grp.setAttribute('tabindex', '0'); grp.setAttribute('role', 'button');

    let s = '<rect class="hit" x="' + (col * cw) + '" y="' + yTop + '" width="' + cw + '" height="' + ch + '"/>';
    for (let k = 1; k < n; k++) s += '<line x1="' + pts[k - 1][0].toFixed(1) + '" y1="' + pts[k - 1][1].toFixed(1) + '" x2="' + pts[k][0].toFixed(1) + '" y2="' + pts[k][1].toFixed(1) + '"/>';
    // a finished lesson's star is lit (progress kept in this browser, see progress.js)
    const P = window.GalileoProgress, lit = k => !!(P && P.done(g.lessons[k][1]));
    for (let k = 1; k < n; k++) if (lit(k - 1) && lit(k)) s += '<line class="lit" x1="' + pts[k - 1][0].toFixed(1) + '" y1="' + pts[k - 1][1].toFixed(1) + '" x2="' + pts[k][0].toFixed(1) + '" y2="' + pts[k][1].toFixed(1) + '"/>';
    pts.forEach((p, k) => {
      const rad = k === 0 ? 3.4 : 1.6 + r() * 1.3, xy = 'cx="' + p[0].toFixed(1) + '" cy="' + p[1].toFixed(1) + '"';
      if (lit(k)) s += '<circle class="halo" ' + xy + ' r="' + (rad + 4.5).toFixed(2) + '"/>';
      const cls = [k === 0 && g.id === 'tour' ? 'first' : '', lit(k) ? 'lit' : ''].filter(Boolean).join(' ');
      s += '<circle ' + (cls ? 'class="' + cls + '" ' : '') + xy + ' r="' + (lit(k) ? rad + .8 : rad).toFixed(2) + '"><title>' + esc(g.lessons[k][0]) + (lit(k) ? ' (done)' : '') + '</title></circle>';
    });
    const nd = g.lessons.filter((_, k) => lit(k)).length;
    const label = cw < 170 && SHORT[g.title] ? SHORT[g.title] : g.title;
    const fs = cw < 125 ? 10.5 : 12, lines = fitLabel(label, cw - 10, fs), cx = col * cw + cw / 2;
    const ly = yTop + ch * .9 - (lines.length - 1) * (fs + 2);
    s += '<text x="' + cx + '" y="' + ly.toFixed(1) + '" text-anchor="middle"' + (fs !== 12 ? ' style="font-size:' + fs + 'px"' : '') + '>' +
      lines.map((t, i) => '<tspan x="' + cx + '"' + (i ? ' dy="' + (fs + 2) + '"' : '') + '>' + esc(t) + '</tspan>').join('') + '</text>';
    grp.innerHTML = s;
    grp.setAttribute('aria-label', g.title + ', ' + n + (n === 1 ? ' lesson' : ' lessons') + (nd ? ', ' + nd + ' done' : ''));
    grp.dataset.id = g.id;
    grp.addEventListener('click', () => choose(g, true));
    grp.addEventListener('keydown', ev => { if (ev.key === 'Enter' || ev.key === ' ') { ev.preventDefault(); choose(g, true); } });
    // hovering previews a path; the chosen one comes back when the pointer leaves the chart,
    // so the pointer can cross other constellations on its way to the card
    grp.addEventListener('mouseenter', () => { if (matchMedia('(hover: hover)').matches) highlight(g); });
    svg.append(grp);
  });
  host.textContent = ''; host.append(svg);
}
let measure;
function fitLabel(t, max, fs) {
  // one line if it fits the cell, else two lines split at the space nearest the middle
  measure = measure || document.createElement('canvas').getContext('2d');
  measure.font = '500 ' + fs + 'px ' + getComputedStyle(document.body).fontFamily;
  if (measure.measureText(t).width <= max || !t.includes(' ')) return [t];
  const w = t.split(' '); let best = null;
  for (let k = 1; k < w.length; k++) {
    const a = w.slice(0, k).join(' '), b = w.slice(k).join(' ');
    const m = Math.max(measure.measureText(a).width, measure.measureText(b).width);
    if (!best || m < best[0]) best = [m, a, b];
  }
  return [best[1], best[2]];
}
function highlight(g) {
  $('#atlas').querySelectorAll('.c').forEach(c => c.classList.toggle('on', c.dataset.id === g.id));
  showPath(g);
}
function choose(g, tapped) {
  current = g.id; highlight(g);
  // in the one-column layout the card sits below the chart: bring it into view
  const c = $('#pathcard'), r = c.getBoundingClientRect();
  if (tapped && (r.top < 0 || r.top > innerHeight * .6)) c.scrollIntoView({ behavior: 'smooth', block: 'start' });
}
$('#atlas').addEventListener('mouseleave', () => { const g = PATHS.find(q => q.id === current); if (g) highlight(g); });
function showPath(g) {
  const c = $('#pathcard'); c.textContent = '';
  const n = g.lessons.length, P = window.GalileoProgress;
  const byId = Object.fromEntries(PATHS.map(q => [q.id, q]));
  const done = P ? P.count(g) : 0;
  c.append(el('div', 'count', (g.level ? g.level + ' · ' : '') + n + (n === 1 ? ' lesson' : ' lessons') + (done ? ', ' + done + ' done' : '')), el('h3', null, g.title + (P && P.pathDone(g) ? ' ✓' : '')));
  if (g.outcome) c.append(el('p', 'outcome', g.outcome));
  if (g.prereqs && g.prereqs.length) {
    const qs = g.prereqs.map(([, id]) => byId[id]).filter(Boolean);
    const ok = P && P.cleared(qs);
    const pr = el('p', 'prereq' + (ok ? ' ok' : ''));
    pr.append(el('span', 'box', ok ? '✓' : ''), (ok ? 'Prerequisites done: ' : 'Needs ') + g.prereqs.map(q => q[0]).join(', '));
    c.append(pr);
  }
  c.append(el('p', null, g.blurb));
  const ol = el('ol');
  g.lessons.slice(0, 6).forEach(([t, id]) => { const li = el('li'); const a = el('a', null, (P && P.done(id) ? '✓ ' : '') + t); a.href = 'playground/#lesson/' + id; li.append(a); ol.append(li); });
  if (n > 6) ol.append(el('li', 'more', 'and ' + (n - 6) + ' more'));
  const next = g.lessons.find(([, id]) => !(P && P.done(id))) || g.lessons[0];
  const go = el('a', 'btn primary', (done && done < n ? 'Continue ' : 'Start ') + g.title); go.href = 'playground/#lesson/' + next[1];
  c.append(ol, go);
}
if (PATHS.length) {
  $('#n-paths').textContent = PATHS.length;
  $('#n-lessons').textContent = PATHS.reduce((n, g) => n + g.lessons.length, 0);
  drawAtlas(); showPath(PATHS.find(g => g.id === current) || PATHS[0]);
  let rz; addEventListener('resize', () => { clearTimeout(rz); rz = setTimeout(drawAtlas, 150); });
  // lessons finished in another tab, or before coming back to this page, light up their stars
  const redraw = () => { atlasW = 0; drawAtlas(); const g = PATHS.find(q => q.id === current); if (g) highlight(g); };
  addEventListener('storage', e => { if (e.key === 'galileo.progress.v1') { if (window.GalileoProgress) window.GalileoProgress.reload(); redraw(); } });
  addEventListener('pageshow', e => { if (e.persisted) { if (window.GalileoProgress) window.GalileoProgress.reload(); redraw(); } });
} else { $('.chart').hidden = true; }

/* ---------- the sky behind the headline ---------- */
(function sky() {
  const cv = $('#sky'), ctx = cv.getContext('2d'); let stars = [], w = 0, h = 0, raf = 0;
  const color = () => getComputedStyle(document.documentElement).getPropertyValue('--star').trim() || '#888';
  function size() {
    const dpr = Math.min(2, devicePixelRatio || 1); w = cv.clientWidth; h = cv.clientHeight;
    cv.width = w * dpr; cv.height = h * dpr; ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    const r = rng('hero' + Math.round(w / 100));
    stars = Array.from({ length: Math.round(w * h / 5200) }, () => ({ x: r() * w, y: r() * h, s: r() * 1.2 + .25, p: r() * 6.28, v: .4 + r() * 1.2 }));
  }
  function draw(t) {
    ctx.clearRect(0, 0, w, h); ctx.fillStyle = color();
    for (const s of stars) {
      ctx.globalAlpha = .18 + .32 * (reduce ? .5 : (Math.sin(s.p + t / 1000 * s.v) * .5 + .5));
      ctx.beginPath(); ctx.arc(s.x, s.y, s.s, 0, 6.283); ctx.fill();
    }
    ctx.globalAlpha = 1;
    if (!reduce && !document.hidden) raf = requestAnimationFrame(draw);
  }
  size(); draw(0);
  let lastW = w;
  addEventListener('resize', () => { if (cv.clientWidth === lastW && Math.abs(cv.clientHeight - h) < 2) return; lastW = cv.clientWidth; cancelAnimationFrame(raf); size(); draw(performance.now()); });
  document.addEventListener('visibilitychange', () => { cancelAnimationFrame(raf); if (!document.hidden) draw(performance.now()); });
})();

/* ---------- starting the engine ---------- */
let starting = null;
function start() {
  if (starting) return starting;
  setEngine('loading', 'Starting', ' engine');
  starting = (async () => {
    try {
      module = await WebAssembly.compileStreaming(fetch('playground/galileo.wasm')).catch(async () =>
        WebAssembly.compile(await (await fetch('playground/galileo.wasm')).arrayBuffer()));
      await spawn();
      await refreshSections();
      ready = true;
      setEngine('ready', 'Ready', ' · on this device', 'on this device · live');
      refreshConsole();
      return true;
    } catch (err) {
      setEngine('off', 'Open', ' the playground', 'worked out by Galileo');
      console.warn('The Galileo engine could not start here:', err);
      return false;
    }
  })();
  return starting;
}
/* work the page's own examples again, here, so the numbers on it come from this device */
async function refreshSections() {
  for (let i = 0; i < DEMOS.round.length; i++) {
    const { reply, ms } = await run(DEMOS.round[i]);
    if (!reply.error) roundCells[i].replaceChildren(el('div', 'in', DEMOS.round[i]), render(reply), meta(ms, DEMOS.round.slice(0, i + 1)));
  }
  for (let i = 0; i < DEMOS.facts.length; i++) {
    const code = DEMOS.facts[i]; const { reply, ms } = await run(code);
    if (!reply.error) factCells[i].replaceChildren(el('div', 'in', code), render(reply), meta(ms, [code]), el('p', 'why', WHY[code] || ''));
  }
  const tool = await run(DEMOS.tool); const t = (tool.reply.outputs || []).find(o => o.text != null); if (t) $('#tool-res').textContent = t.text;
  await resetEngine();          // the console starts from a clean session
}
async function refreshConsole() {
  if (userTook) return;         // the visitor is already typing: leave the console to them
  for (let i = 0; i < firstCells.length; i++) {
    if (userTook) return;
    const code = DEMOS.hero[i].code; const { reply, ms } = await run(code, { keep: true });
    const fresh = cell(code, reply, ms, heroNote(code), session.slice());
    firstCells[i].replaceWith(fresh); firstCells[i] = fresh;
  }
  shareBtn.disabled = !session.length;
  typeNext();
}
$('#engine').addEventListener('click', () => { if ($('#engine').dataset.state === 'off') location.href = 'playground/'; else start(); });
if (saveData) setEngine('idle', 'Tap to start', '', 'tap to start');
else if (phone && 'IntersectionObserver' in window) {
  setEngine('idle', 'Tap to start', '', 'tap to start');
  const seen = new IntersectionObserver(es => { if (es.some(e => e.isIntersecting)) { seen.disconnect(); start(); } }, { rootMargin: '0px 0px 200px 0px' });
  seen.observe(log);
} else start();
})();

/* ---------- the menu on narrow screens ---------- */
(function () {
  const btn = document.getElementById('menu-btn'), menu = document.getElementById('menu');
  if (!btn || !menu) return;
  const set = open => { menu.hidden = !open; btn.setAttribute('aria-expanded', String(open)); };
  btn.addEventListener('click', () => set(menu.hidden));
  menu.addEventListener('click', e => { if (e.target.closest('a, [data-search]')) set(false); });
  addEventListener('keydown', e => { if (e.key === 'Escape') set(false); });
})();
