/*
 * Galileo on your website.
 *
 *   <script src="https://cascala.github.io/igalileo/embed/galileo.js" defer></script>
 *   <pre class="galileo">deriv(sin(x)^2, x)</pre>
 *
 * Every <pre class="galileo"> becomes an editable block with a Run button; results
 * (typeset math, interactive plots, explanations) appear under it. All blocks on a
 * page share one Galileo session, so a later block can use what an earlier one defined.
 *
 *   data-autorun   run the block when the page opens
 *   data-hidden    hide the block; it runs (in page order) before any other block runs
 *   data-readonly  show the code without letting readers edit it
 *
 * A whole document in Markdown works too, from a file next to the page or written in it:
 *
 *   <div data-galileo="notes.md"></div>
 *   <script type="text/markdown" class="galileo"> ...Markdown... </script>
 *
 * Its ```galileo blocks are live, and `= expression` in a sentence or in $math$ shows the value. Every
 * change runs the document again from the top, in a session of its own.
 *
 * Galileo itself runs in the reader's browser (WebAssembly); nothing is sent anywhere.
 * For pages opened from disk (file://), keep this file next to galileo.wasm.js and
 * vendor/, as in galileo-embed.zip.
 *
 * Script use: Galileo.run(code) resolves to the engine's reply
 * ({outputs: [...], error}); Galileo.render(reply, element) shows it. Galileo.reset()
 * forgets every variable. Galileo.document(element) makes an element hold a document:
 * .open(text) shows and runs it, .text is the text with the reader's changes.
 */
(function () {
  'use strict';
  if (window.Galileo && window.Galileo.version) return; // included twice
  const script = document.currentScript;
  const base = script ? script.src.replace(/[^/]*([?#].*)?$/, '') : './';

  // ---------- the engine, in a worker ----------
  // The worker is made from this source as a Blob, so the page may live on any site.
  const WORKER = `
    const enc = new TextEncoder(), dec = new TextDecoder();
    let e = null;
    const buf = b => { const p = e.galileo_alloc(b.length); new Uint8Array(e.memory.buffer, p, b.length).set(b); return p; };
    const text = n => dec.decode(new Uint8Array(e.memory.buffer, e.galileo_reply_ptr(), n));
    self.onmessage = async ev => {
      const { id, op, code, wasm } = ev.data;
      try {
        if (op === 'init') {
          const { instance } = await WebAssembly.instantiate(wasm, {});
          e = instance.exports;
          const w = crypto.getRandomValues(new Uint32Array(2));
          e.galileo_seed((BigInt(w[0]) << 32n) | BigInt(w[1]));
          self.postMessage({ id, reply: '{}' });
          return;
        }
        if (op === 'put') {
          const p = enc.encode(ev.data.path), pp = buf(p), dp = buf(ev.data.data);
          e.galileo_fs_put(pp, p.length, dp, ev.data.data.length);
          self.postMessage({ id, reply: '{}' });
          return;
        }
        if (op === 'reset') { e.galileo_reset(); self.postMessage({ id, reply: '{}' }); return; }
        const b = enc.encode(code);
        self.postMessage({ id, reply: text(e.galileo_execute(buf(b), b.length)) });
      } catch (err) {
        self.postMessage({ id, crash: String(err) });
      }
    };`;

  let wasmBytes = null;
  function fetchWasm() {
    if (!wasmBytes) {
      const viaScript = () => loadScript(base + 'galileo.wasm.js').then(() => {
        const s = atob(window.GALILEO_WASM_BASE64 || '');
        const b = new Uint8Array(s.length);
        for (let i = 0; i < s.length; i++) b[i] = s.charCodeAt(i);
        return b.buffer;
      });
      // file:// pages cannot fetch; a script tag still loads there
      wasmBytes = location.protocol === 'file:' ? viaScript()
        : fetch(base + 'galileo.wasm').then(r => {
          if (!r.ok) throw new Error(r.status);
          return r.arrayBuffer();
        }).catch(viaScript);
    }
    return wasmBytes;
  }

  // `files` are {name, url} the engine gets when it starts, for read("name")
  function makeEngine(files) {
    let worker = null, ready = null, nextId = 1, queue = Promise.resolve();
    const pending = new Map();
    function send(msg) {
      const id = nextId++;
      return new Promise((resolve, reject) => {
        pending.set(id, { resolve, reject });
        worker.postMessage(Object.assign({ id }, msg));
      });
    }
    function begin() {
      const mine = worker = new Worker(URL.createObjectURL(new Blob([WORKER], { type: 'text/javascript' })));
      mine.onmessage = ev => {
        const p = pending.get(ev.data.id);
        if (!p) return;
        pending.delete(ev.data.id);
        if (ev.data.crash) p.reject(new Error(ev.data.crash));
        else p.resolve(JSON.parse(ev.data.reply || '{}'));
      };
      return ready = (async () => {
        const wasm = await fetchWasm();
        if (worker !== mine) throw new Error('stopped');
        await send({ op: 'init', wasm });
        for (const f of files || []) {
          const got = await fetch(f.url);
          if (!got.ok) throw new Error('could not load ' + f.name);
          const data = new Uint8Array(await got.arrayBuffer());
          if (worker !== mine) throw new Error('stopped');
          await send({ op: 'put', path: f.name, data });
        }
      })();
    }
    const start = () => ready || begin();
    function ask(msg) {
      const job = queue.then(start).then(() => send(msg));
      queue = job.catch(() => {});
      return job;
    }
    return {
      start,
      started: () => !!ready,
      run: code => ask({ op: 'execute', code }),
      // forget every variable and function, after the runs already waiting
      reset: () => ask({ op: 'reset' }),
      // a crash or Stop: throw the engine away; the next run starts a fresh one
      restart() {
        if (worker) worker.terminate();
        for (const p of pending.values()) p.reject(new Error('stopped'));
        pending.clear();
        worker = ready = null;
      },
    };
  }
  // the page's own engine, for its <pre class="galileo"> blocks
  const shared = makeEngine();
  const { run, reset } = shared;
  function restart() { shared.restart(); setupDone = null; }

  // ---------- libraries for math and plots (loaded when first needed) ----------
  const loaded = {};
  function loadScript(src) {
    if (!loaded[src]) {
      loaded[src] = new Promise((resolve, reject) => {
        const s = document.createElement('script');
        s.src = src;
        s.onload = resolve;
        s.onerror = () => reject(new Error('could not load ' + src));
        document.head.appendChild(s);
      });
    }
    return loaded[src];
  }
  function loadCss(href) {
    if (loaded[href]) return;
    loaded[href] = true;
    const l = document.createElement('link');
    l.rel = 'stylesheet';
    l.href = href;
    document.head.appendChild(l);
  }
  function mathLibs() {
    loadCss(base + 'vendor/katex/katex.min.css');
    return Promise.all([loadScript(base + 'vendor/katex/katex.min.js'), loadScript(base + 'vendor/marked.min.js')]);
  }

  // ---------- showing results ----------
  function el(tag, cls, text) {
    const e = document.createElement(tag);
    if (cls) e.className = cls;
    if (text !== undefined) e.textContent = text;
    return e;
  }
  const escape = s => s.replace(/&/g, '&amp;').replace(/</g, '&lt;');
  // A LaTeX result that KaTeX cannot typeset is shown as plain text instead of red source
  function texOk(src) {
    try {
      window.katex.renderToString(src.trim().replace(/^\$\$?|\$\$?$/g, ''), { displayMode: true, throwOnError: true });
      return true;
    } catch (e) {
      return false;
    }
  }
  function tex(src, display) {
    try {
      return window.katex.renderToString(src, { displayMode: display, throwOnError: false, output: 'html' });
    } catch (e) {
      return '<code>' + escape(src) + '</code>';
    }
  }
  // Markdown with $...$ and $$...$$ math; math is set aside so Markdown leaves it alone
  function markdown(src) {
    const marked = window.marked;
    if (!marked || !window.katex) return '<pre>' + escape(src) + '</pre>';
    const math = [];
    const keep = s => '@@GGMATH' + (math.push(s) - 1) + '@@';
    src = src.replace(/^```[^\n]*\n([\s\S]*?)\n```[ \t]*$/gm, (_, m) => keep({ block: m }));
    src = src.replace(/(`+)([\s\S]*?)\1/g, m => keep({ code: m }));
    src = src.replace(/\$\$([\s\S]+?)\$\$/g, (_, m) => keep({ tex: m, display: true }));
    src = src.replace(/\$((?:[^$\n]|\n(?!\s*\n))+?)\$/g, (_, m) => keep({ tex: m, display: false }));
    return marked.parse(src).replace(/@@GGMATH(\d+)@@/g, (_, i) => {
      const m = math[+i];
      if (m.block !== undefined) return '<pre>' + escape(m.block) + '</pre>';
      if (m.code) return marked.parseInline(m.code);
      return tex(m.tex, m.display);
    });
  }
  function plot(d, box) {
    const fig = JSON.parse(d['application/vnd.plotly.v1+json']);
    const is3d = (fig.data || []).some(t => /3d|surface|mesh/.test(t.type || ''));
    const wrap = el('div', 'gg-plot');
    if (d['image/svg+xml']) wrap.innerHTML = d['image/svg+xml'];
    box.appendChild(wrap);
    loadScript(base + 'vendor/plotly.min.js').then(() => {
      const div = el('div');
      const w = wrap.clientWidth || 600;
      const layout = Object.assign({}, fig.layout, {
        autosize: true,
        margin: Object.assign({ l: 50, r: 20, t: 30, b: 45 }, (fig.layout || {}).margin),
      });
      delete layout.width;
      layout.height = is3d ? Math.min(520, Math.max(340, w * 0.8)) : Math.min(420, Math.max(260, w * 0.62));
      if (fig.frames) layout.height += 100;
      wrap.replaceChildren(div);
      window.Plotly.newPlot(div, { data: fig.data, layout, frames: fig.frames,
        config: { responsive: true, displaylogo: false, displayModeBar: innerWidth < 600 ? false : 'hover' } });
    }).catch(() => { /* no Plotly: the picture stays */ });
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
    const wrap = el('div', 'gg-result');
    wrap.dataset.plain = plain;
    const b = el('button', 'gg-copy');
    b.type = 'button';
    b.title = 'Copy';
    b.setAttribute('aria-label', 'Copy result');
    b.innerHTML = COPY_ICON;
    b.onclick = async ev => {
      ev.stopPropagation();
      if (!await copyText(plain)) { b.title = 'Copying is not allowed here.'; return; }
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
    const resultOf = n => (n.nodeType === 1 ? n : n.parentElement)?.closest('.gg-result[data-plain]');
    const a = resultOf(range.startContainer), z = resultOf(range.endContainer);
    if (!a && !z && ![...document.querySelectorAll('.gg-result[data-plain]')].some(r => range.intersectsNode(r))) return;
    if (a) range.setStartBefore(a);
    if (z) range.setEndAfter(z);
    const box = document.createElement('div');
    box.style.cssText = 'position:fixed;left:-9999px;top:0;white-space:normal';
    box.appendChild(range.cloneContents());
    box.querySelectorAll('.gg-result[data-plain]').forEach(r => r.replaceWith(el('pre', '', r.dataset.plain)));
    box.querySelectorAll('.gg-copy').forEach(b => b.remove());
    document.body.appendChild(box);
    const text = box.innerText.replace(/\n{3,}/g, '\n\n').trim();
    box.remove();
    ev.clipboardData.setData('text/plain', text);
    ev.preventDefault();
  }

  async function render(res, box) {
    const outs = res.outputs || [];
    if (outs.some(o => o.data && (o.data['text/markdown'] || o.data['text/latex']))) {
      await mathLibs().catch(() => {});
    }
    for (const o of outs) {
      if ('text' in o) { box.appendChild(el('pre', 'gg-text', o.text)); continue; }
      const d = o.data || {};
      if (o.notes) {
        const n = el('div', 'gg-notes');
        n.innerHTML = markdown((d['text/markdown'] || d['text/plain'] || '').replace(/^> ?/gm, ''));
        box.appendChild(n);
      } else if (d['audio/wav']) {
        const audio = document.createElement('audio');
        audio.className = 'gg-sound';
        audio.controls = true;
        const bytes = Uint8Array.from(atob(d['audio/wav']), c => c.charCodeAt(0));
        audio.src = URL.createObjectURL(new Blob([bytes], { type: 'audio/wav' }));
        // the code that makes the sound, unless it is long (a sum written out term by term)
        if (d['text/plain'].length <= 200) box.appendChild(copyable(el('pre', 'gg-text', d['text/plain']), d['text/plain']));
        box.appendChild(audio);
      } else if (d['application/vnd.plotly.v1+json']) plot(d, box);
      else if (d['image/svg+xml']) { const w = el('div', 'gg-plot'); w.innerHTML = d['image/svg+xml']; box.appendChild(w); }
      else if (d['text/latex'] && !d['text/markdown'] && d['text/plain'] && !texOk(d['text/latex'])) box.appendChild(copyable(el('pre', 'gg-text', d['text/plain']), d['text/plain']));
      else if (d['text/markdown'] || d['text/latex']) {
        const m = el('div', 'gg-math');
        m.innerHTML = markdown(d['text/markdown'] || d['text/latex']);
        box.appendChild(copyable(m, d['text/plain']));
      } else box.appendChild(copyable(el('pre', 'gg-text', d['text/plain'] || ''), d['text/plain']));
    }
    if (res.error) {
      box.appendChild(el('div', 'gg-error', (res.error.ename === 'SyntaxError' ? 'Syntax error: ' : 'Error: ') + res.error.evalue.replace(/^parse error: /, '')));
    }
  }

  // ---------- blocks ----------
  const CSS = `
.galileo-cell{--gg-bg:#fff;--gg-code:#f6f5f1;--gg-ink:#17202f;--gg-muted:#5d6675;--gg-line:#e2dfd8;--gg-accent:#d9820b;--gg-accent-ink:#fff;--gg-error:#b3261e;--gg-error-bg:#fdecea;
  margin:1em 0;border:1px solid var(--gg-line);border-radius:8px;background:var(--gg-bg);color:var(--gg-ink);overflow:hidden;font:15px/1.5 system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;text-align:left}
@media (prefers-color-scheme:dark){.galileo-cell:not(.gg-light){--gg-bg:#161e2e;--gg-code:#1d2638;--gg-ink:#e8eaf0;--gg-muted:#9aa3b5;--gg-line:#273149;--gg-accent:#fca311;--gg-accent-ink:#14213d;--gg-error:#ff8a80;--gg-error-bg:#3a1d1d}}
.galileo-cell textarea{display:block;width:100%;box-sizing:border-box;margin:0;border:0;padding:10px 12px;background:var(--gg-code);color:var(--gg-ink);font:14px/1.5 ui-monospace,"SF Mono",Menlo,Consolas,monospace;resize:none;overflow:hidden;outline:none;tab-size:2}
.galileo-cell textarea:focus{box-shadow:inset 0 0 0 2px var(--gg-accent)}
@media (max-width:720px){.galileo-cell textarea{font-size:16px}}
.galileo-cell .gg-bar{display:flex;align-items:center;gap:8px;padding:6px 10px;border-top:1px solid var(--gg-line)}
.galileo-cell button{font:inherit;font-size:14px;border-radius:6px;padding:3px 12px;cursor:pointer;border:1px solid var(--gg-line);background:transparent;color:var(--gg-ink)}
.galileo-cell button.gg-run{background:var(--gg-accent);border-color:var(--gg-accent);color:var(--gg-accent-ink);font-weight:600}
.galileo-cell button:focus-visible{outline:2px solid var(--gg-accent);outline-offset:2px}
.galileo-cell .gg-hint{color:var(--gg-muted);font-size:13px;margin-left:auto}
.galileo-cell .gg-out{padding:0 12px;overflow-x:auto}
.galileo-cell .gg-out:not(:empty){padding:8px 12px 10px;border-top:1px solid var(--gg-line)}
.galileo-cell .gg-text{margin:.2em 0;font:14px/1.45 ui-monospace,"SF Mono",Menlo,Consolas,monospace;white-space:pre-wrap;background:none;border:0;padding:0;color:inherit}
.galileo-cell .gg-math{margin:.3em 0}
.galileo-cell .gg-result{display:flex;align-items:flex-start;gap:8px;width:fit-content}
.galileo-cell .gg-result>:first-child{min-width:0}
.galileo-cell button.gg-copy{flex:none;display:grid;place-items:center;width:28px;height:28px;padding:0;border-color:transparent;color:var(--gg-muted);opacity:0;transition:opacity .15s}
.galileo-cell .gg-result:hover .gg-copy,.galileo-cell button.gg-copy:focus-visible,.galileo-cell button.gg-copy.done{opacity:1}
.galileo-cell button.gg-copy:hover{border-color:var(--gg-line);color:var(--gg-ink)}
.galileo-cell button.gg-copy.done{color:var(--gg-accent)}
@media (hover:none){.galileo-cell button.gg-copy{opacity:.7}}
.galileo-cell .gg-notes{margin:.4em 0;padding:4px 10px;border-left:3px solid var(--gg-accent);color:var(--gg-muted);font-size:14px}
.galileo-cell .gg-notes p{margin:.3em 0}
.galileo-cell .gg-sound{display:block;width:100%;max-width:420px;margin:.4em 0}
.galileo-cell .gg-plot{max-width:100%;margin:.4em 0}
.galileo-cell .gg-plot svg{max-width:100%;height:auto}
.galileo-cell .gg-error{margin:.3em 0;padding:6px 10px;border-radius:6px;background:var(--gg-error-bg);color:var(--gg-error);white-space:pre-wrap;font:13.5px/1.45 ui-monospace,Menlo,Consolas,monospace}
.galileo-cell .gg-busy{color:var(--gg-muted);font-size:14px}
.galileo-cell.gg-readonly textarea{cursor:default}
.gd-val{border-bottom:1px dotted #d9820b}
.gd-val.bad{color:#b3261e;border-bottom-color:#b3261e;font:.86em ui-monospace,Menlo,Consolas,monospace}
.gd-val.wait,.gd-tex.wait{opacity:.5}
.gd-saved .gd-val:not(.bad){border-bottom:0}
.gd-saved :is(.gd-val,.gd-tex).changed{border-radius:3px;background:rgba(252,163,17,.28);box-shadow:0 0 0 2px rgba(252,163,17,.28)}
.galileo-cell .gg-hint.ok::before{content:"✓ ";color:#2e8b57;font-weight:700}
.galileo-cell .gg-hint.ok{animation:gg-done .9s ease-out}
.galileo-cell .gg-hint.bad{color:var(--gg-error)}
@keyframes gg-done{0%,35%{color:#2e8b57}}
@media (prefers-reduced-motion:reduce){.galileo-cell .gg-hint.ok{animation:none}}
.galileo-cell.gd-hide:not(.gd-open) .gg-bar{display:none}
.galileo-cell .gg-out.stale{opacity:.55;transition:opacity .2s .25s}
.galileo-cell.gd-hide:not(.gd-open){border:0;background:none;overflow:visible}
.galileo-cell.gd-hide:not(.gd-open) textarea{display:none}
.galileo-cell.gd-hide:not(.gd-open) .gg-out:not(:empty){border-top:0;padding:0}
.galileo-cell .gd-code{display:block;margin:4px 0 4px auto;border:0;padding:4px 8px;font-size:13px;color:var(--gg-muted)}
.gd-status.galileo-cell{position:sticky;bottom:12px;z-index:5;width:fit-content;max-width:100%;margin:16px auto;padding:7px 8px 7px 14px;display:flex;align-items:center;gap:10px;border-radius:999px;font-size:14px;box-shadow:0 4px 18px rgba(0,0,0,.16)}
.gd-status.galileo-cell[hidden]{display:none}
@media print{.gd-status.galileo-cell,.galileo-cell .gd-code,.galileo-cell .gg-copy,.galileo-cell .gg-bar{display:none}}`;

  function addCss() {
    if (document.getElementById('galileo-embed-css')) return;
    const st = el('style');
    st.id = 'galileo-embed-css';
    st.textContent = CSS;
    document.head.appendChild(st);
    document.addEventListener('copy', copyResults);
  }

  const cells = [];
  let setupDone = null;

  // the hidden blocks run first, once per session
  function setup() {
    if (!setupDone) {
      setupDone = (async () => {
        for (const c of cells) if (c.hidden) await runCell(c, true);
      })();
    }
    return setupDone;
  }

  async function runCell(c, isSetup) {
    if (!isSetup) await setup();
    const code = c.code();
    if (!code.trim()) { c.out.replaceChildren(); return; }
    c.out.replaceChildren(el('div', 'gg-busy', shared.started() ? 'Running…' : 'Starting Galileo…'));
    c.setBusy(true);
    try {
      const res = await run(code);
      const box = document.createDocumentFragment();
      const holder = el('div');
      await render(res, holder);
      box.append(...holder.childNodes);
      c.out.replaceChildren(box);
    } catch (e) {
      c.out.replaceChildren(el('div', 'gg-error', e.message === 'stopped' ? 'Stopped.' : 'Galileo stopped unexpectedly (' + e.message + '). Run again to start over.'));
      if (e.message !== 'stopped') restart();
    } finally {
      c.setBusy(false);
    }
  }

  function grow(t) {
    t.style.height = 'auto';
    t.style.height = t.scrollHeight + 'px';
  }

  function makeCell(pre) {
    const code = (pre.textContent || '').replace(/^\n/, '').replace(/\s+$/, '');
    const hidden = pre.hasAttribute('data-hidden');
    const c = { hidden, autorun: pre.hasAttribute('data-autorun') };
    if (hidden) {
      pre.style.display = 'none';
      c.code = () => code;
      c.out = el('div');
      c.setBusy = () => {};
      cells.push(c);
      return;
    }
    const box = el('div', 'galileo-cell');
    if (pre.id) box.id = pre.id;
    const readonly = pre.hasAttribute('data-readonly');
    if (readonly) box.classList.add('gg-readonly');
    const ta = el('textarea');
    ta.value = code;
    ta.spellcheck = false;
    ta.autocapitalize = 'off';
    ta.setAttribute('autocorrect', 'off');
    ta.readOnly = readonly;
    ta.rows = 1;
    ta.setAttribute('aria-label', 'Galileo code');
    const bar = el('div', 'gg-bar');
    const runBtn = el('button', 'gg-run', 'Run');
    runBtn.type = 'button';
    const stopBtn = el('button', '', 'Stop');
    stopBtn.type = 'button';
    stopBtn.hidden = true;
    const resetBtn = el('button', '', 'Reset');
    resetBtn.type = 'button';
    resetBtn.title = 'Put the original code back';
    resetBtn.hidden = true;
    const hint = el('span', 'gg-hint', readonly ? '' : 'Shift+Enter runs');
    bar.append(runBtn, stopBtn, resetBtn, hint);
    const out = el('div', 'gg-out');
    out.setAttribute('aria-live', 'polite');
    box.append(ta, bar, out);
    pre.replaceWith(box);
    Object.assign(c, {
      code: () => ta.value,
      out,
      setBusy(b) { runBtn.disabled = b; stopBtn.hidden = !b; },
    });
    runBtn.onclick = () => runCell(c);
    stopBtn.onclick = () => restart();
    resetBtn.onclick = () => { ta.value = code; resetBtn.hidden = true; grow(ta); };
    ta.addEventListener('input', () => { grow(ta); resetBtn.hidden = ta.value === code; });
    ta.addEventListener('keydown', ev => {
      if (ev.key === 'Enter' && (ev.shiftKey || ev.ctrlKey || ev.metaKey)) {
        ev.preventDefault();
        runCell(c);
      } else if (ev.key === 'Tab' && !ev.shiftKey && !readonly) {
        ev.preventDefault();
        ta.setRangeText('  ', ta.selectionStart, ta.selectionEnd, 'end');
        grow(ta);
      }
    });
    cells.push(c);
    requestAnimationFrame(() => grow(ta));
    addEventListener('resize', () => grow(ta));
  }

  // ---------- documents: Markdown with live blocks and values ----------
  const attr = s => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
  // a value inside math
  const VALUE = /`=(?!=)\s*([^`]*[^`\s])\s*`/;
  // Markdown where HTML is only text, with $math$ and `= values`
  function parser(address) {
    const typeset = (src, display) => VALUE.test(src) ? `<span class="gd-tex wait"${display ? ' data-display="1"' : ''} data-tex="${attr(src)}">…</span>`
      : window.katex.renderToString(src, { displayMode: display, throwOnError: false });
    return new window.marked.Marked({
      renderer: {
        heading(body, level, raw) {
          const id = raw.toLowerCase().replace(/<[^>]*>/g, '').replace(/[^\p{L}\p{N}\s_-]/gu, '').trim().replace(/\s+/g, '-');
          return `<h${level} id="${attr(id)}">${body}</h${level}>\n`;
        },
        html: h => /^\s*<!--/.test(h) ? '' : attr(h),
        link(href, title, body) {
          const to = address(href, ['https:', 'http:', 'mailto:']);
          return to ? `<a href="${attr(to)}"${title ? ` title="${attr(title)}"` : ''} rel="noopener">${body}</a>` : body;
        },
        image(href, title, alt) {
          const to = address(href, ['https:', 'data:']);
          return to ? `<img src="${attr(to)}" alt="${attr(alt)}" loading="lazy">` : attr(alt);
        },
      },
      extensions: [
        // inline code that starts with = (but not ==) is a value
        { name: 'value', level: 'inline', start: s => s.indexOf('`='),
          tokenizer(s) {
            const m = /^`=(?!=)\s*([^`]*[^`\s])\s*`(?!`)/.exec(s);
            if (m) return { type: 'value', raw: m[0], expr: m[1].replace(/\s*\n\s*/g, ' ') };
          },
          renderer: t => `<span class="gd-val wait" data-expr="${attr(t.expr)}">…</span>` },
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

  const failed = reply => reply.error && (reply.error.ename === 'SyntaxError' ? 'Syntax error: ' : 'Error: ') + reply.error.evalue.replace(/^parse error: /, '');
  // a result as it stands in a sentence: {text}, {tex} or {bad: what went wrong}
  function inSentence(expr, reply) {
    const out = (reply.outputs || []).find(o => !o.notes && (o.data || 'text' in o));
    if (reply.error || !out) return { bad: failed(reply) || 'This gives nothing.' };
    const d = out.data || { 'text/plain': out.text.trim() }, plain = d['text/plain'] || '';
    const latex = (d['text/latex'] || '').trim().replace(/^\$\$?|\$\$?$/g, '');
    if (/^".*"$/.test(plain)) return { text: plain.slice(1, -1) };
    if (/^-?\d+(\.\d+)?$/.test(plain)) {
      // round(x, 2) shows two decimals, also when the last one is 0
      const places = +(/^round\(.*,\s*(\d+)\)$/.exec(expr) || [])[1] || 0, [whole, part = ''] = plain.split('.');
      const number = places ? whole + '.' + part.padEnd(places, '0') : plain;
      return { text: number.replace('-', '−'), tex: number };
    }
    return latex ? { tex: latex } : { text: plain };
  }
  // a value, or math with values in it, once all its results are there
  function showValue(it) {
    const got = it.exprs.map((x, i) => inSentence(x, it.replies[i])), span = it.out;
    const bad = got.find(g => g.bad);
    span.classList.remove('wait');
    span.classList.toggle('bad', !!bad);
    span.title = bad ? bad.bad : it.tex ? '' : it.exprs[0];
    const typeset = t => window.katex.renderToString(t, { displayMode: it.display, throwOnError: !it.tex, ...(it.saved !== undefined && { output: 'html' }) });
    if (bad) span.textContent = it.tex || '= ' + it.exprs[0];
    else if (it.tex) {
      let i = 0;
      span.innerHTML = typeset(it.tex.replace(new RegExp(VALUE, 'g'), () => { const g = got[i++]; return g.tex || '\\text{' + g.text + '}'; }));
    } else if (got[0].text !== undefined) span.textContent = got[0].text;
    else {
      try { span.innerHTML = typeset(got[0].tex); } catch (e) { span.textContent = got[0].tex; }
    }
    if (it.saved !== undefined) span.classList.toggle('changed', span.textContent !== it.saved);
  }
  // .gd-val holds one expression, .gd-tex the source of math with expressions in it
  const VALUES = '.gd-val, .gd-tex';
  function valueItem(span) {
    const tex = span.dataset.tex;
    const exprs = tex ? Array.from(tex.matchAll(new RegExp(VALUE, 'g')), m => m[1].replace(/\s*\n\s*/g, ' ')) : [span.dataset.expr];
    return { kind: 'value', tex, exprs, display: span.dataset.display === '1', replies: [], out: span };
  }

  // the names a block sets at the start of a line: x = …, f(x) := …, [a, b] = …
  function assigned(code) {
    const out = [];
    for (const m of code.matchAll(/(?:^|[;\n])\s*([A-Za-z_]\w*)(?:\([^()\n]*\)\s*:=|\s*=(?!=))/g)) out.push(m[1]);
    for (const m of code.matchAll(/(?:^|[;\n])\s*\[([\w\s,]+)\]\s*=(?!=)/g)) out.push(...m[1].split(/[\s,]+/).filter(Boolean));
    return out;
  }
  const names = expr => expr.replace(/"[^"]*"/g, '').match(/[A-Za-z_]\w*/g) || [];

  const SLOW = 1500; // ms: a document that takes longer waits for Run instead of following every key

  /* An element that holds a document. Options, all optional:
   *   from       the address links and pictures in the text are relative to
   *   onchange   called with the text after a reader's change
   *   undo       false: no "Undo my changes"
   *   files      [{name, url}] for read("name")
   * adopt(explain) takes over a page that already shows the document and its results:
   * every .cell with a pre.code and a .out, every .gd-val and every .gd-tex. Nothing runs until a change. */
  function makeDocument(root, opts) {
    opts = opts || {};
    addCss();
    const engine = makeEngine(opts.files);
    let text = '', first = '', from = opts.from || null, settings = {}, items = [];
    let timer = null, turn = 0, took = 0, working = 0, adopted = false;
    // items[0..place) have run in the engine, in order; changed: the text differs from the results
    let place = 0, changed = false, unfinished = false;
    const body = el('div', 'gd-page');

    // ----- the bar at the bottom: shown while running, when there is something to say, or after a change
    const bar = el('div', 'gd-status galileo-cell');
    bar.setAttribute('role', 'status');
    const note = el('span');
    const button = (label, f) => { const b = el('button', '', label); b.type = 'button'; b.onclick = f; return b; };
    const stopB = button('Stop', () => engine.restart());
    const runB = button('Run', () => later(run, 0));
    const undoB = button('Undo my changes', undo);
    runB.className = 'gg-run';
    bar.append(note, stopB, runB, undoB);
    const edited = () => items.some(it => it.kind === 'block' && it.code !== it.original);
    function say(t, state) {
      note.textContent = t;
      note.hidden = !t;
      stopB.hidden = state !== 'busy';
      runB.hidden = state !== 'run';
      undoB.hidden = state === 'busy' || opts.undo === false || !edited();
      bar.hidden = !t && undoB.hidden;
    }

    function later(f, ms) {
      clearTimeout(timer);
      timer = setTimeout(() => Promise.resolve(f()).catch(e => say(e.message)), ms);
    }

    // ----- blocks
    // `at` is where the code starts in the text, or -1 when it is not there as written
    function makeBlock(code, at, hide, out) {
      const box = el('div', 'galileo-cell');
      const ta = el('textarea');
      ta.value = code;
      ta.rows = 1;
      ta.spellcheck = false;
      ta.autocapitalize = 'off';
      ta.setAttribute('autocorrect', 'off');
      ta.setAttribute('aria-label', 'Galileo code');
      if (!out) out = el('div', 'gg-out');
      out.setAttribute('aria-live', 'polite');
      // Run, and whether the result under it is calculated, and when
      const line = el('div', 'gg-bar'), mark = el('span', 'gg-hint', adopted ? 'Saved result' : '');
      const go = button('Run', () => { markAs(item, 'Calculating…'); later(() => run(item), 0); });
      go.className = 'gg-run';
      mark.setAttribute('role', 'status');
      line.append(go, mark);
      box.append(ta, line, out);
      if (hide) {
        box.classList.add('gd-hide');
        const b = button('Show code', () => {
          b.textContent = box.classList.toggle('gd-open') ? 'Hide code' : 'Show code';
          grow(ta);
        });
        b.className = 'gd-code';
        box.append(b);
      }
      const item = { kind: 'block', code, original: code, at, out, ta, mark };
      if (!adopted && at < 0) ta.readOnly = true;
      ta.addEventListener('input', () => {
        grow(ta);
        setCode(item, ta.value);
        markAs(item, took > SLOW ? 'Changed: press Run' : 'Changed');
        if (took > SLOW) { stale(items.indexOf(item)); say('This takes a moment to work out.', 'run'); } else later(run, 500);
      });
      ta.addEventListener('keydown', ev => {
        if (ev.key === 'Enter' && (ev.shiftKey || ev.ctrlKey || ev.metaKey)) { ev.preventDefault(); go.click(); }
      });
      items.push(item);
      return box;
    }
    function markAs(item, t, kind) {
      item.mark.className = 'gg-hint' + (kind ? ' ' + kind : '');
      item.mark.textContent = t;
    }
    const seconds = ms => ms < 10 ? '' : ' in ' + (ms < 1000 ? (ms / 1000).toFixed(2) : (ms / 1000).toFixed(1)) + ' s';
    // put a block's new code into the text, and move the blocks after it along
    function setCode(item, code) {
      if (item.at >= 0) {
        const by = code.length - item.code.length;
        text = text.slice(0, item.at) + code + text.slice(item.at + item.code.length);
        for (const o of items) if (o.kind === 'block' && o.at > item.at) o.at += by;
      }
      item.code = code;
      changed = true;
      if (opts.onchange) opts.onchange(text);
    }
    function undo() {
      for (const it of items) if (it.kind === 'block' && it.code !== it.original) {
        setCode(it, it.original);
        it.ta.value = it.original;
        grow(it.ta);
      }
      later(run, 0);
    }
    // all heights are read together, so the page is laid out once and not once per block
    const fit = () => {
      const all = items.filter(it => it.ta).map(it => it.ta);
      for (const t of all) t.style.height = 'auto';
      const heights = all.map(t => t.scrollHeight);
      all.forEach((t, i) => { t.style.height = heights[i] + 'px'; });
    };
    addEventListener('resize', fit);

    // a link or picture in the text
    function address(href, kinds) {
      if (/^#/.test(href)) return href;
      try {
        const u = new URL(href, from || undefined);
        return kinds.includes(u.protocol) ? u.href : null;
      } catch (e) { return null; }
    }

    async function show(t) {
      await mathLibs();
      text = t.replace(/\r\n?/g, '\n').replace(/^\uFEFF/, '');
      const head = frontMatter(text), md = parser(address);
      settings = head.settings;
      const tokens = md.lexer(text.slice(head.skip));
      items = [];
      changed = true;
      const parts = [];
      let cursor = head.skip, plain = [];
      const flush = () => {
        if (!plain.length) return;
        plain.links = tokens.links;
        const tpl = document.createElement('template');
        tpl.innerHTML = md.parser(plain);
        for (const v of tpl.content.querySelectorAll(VALUES)) items.push(valueItem(v));
        parts.push(tpl.content);
        plain = [];
      };
      for (const token of tokens) {
        const start = text.indexOf(token.raw, cursor);
        if (start >= 0) cursor = start + token.raw.length;
        if (token.type === 'code' && /^galileo\b/.test(token.lang || '')) {
          flush();
          const code = start < 0 ? -1 : token.raw.indexOf(token.text, token.raw.indexOf('\n') + 1);
          parts.push(makeBlock(token.text, code < 0 ? -1 : start + code, /\bhide\b/.test(token.lang)));
        } else plain.push(token);
      }
      flush();
      body.replaceChildren(...parts);
      if (bar.parentNode !== root) root.replaceChildren(body, bar);
      fit();
    }

    // ----- running
    function stale(i, end = items.length) {
      items.forEach((it, k) => { if (k >= i && k < end) it.out.classList.add(it.kind === 'value' ? 'wait' : 'stale'); });
    }
    const CHANCE = /\b(rand\w*|sample|shuffle)\(/;
    // Everything, or up to one block: the ones above it that have not run yet, the block itself
    // and the sentences after it. After a change, or with chance in play, all that follows too.
    async function run(target) {
      const mine = ++turn;
      // a run that is still busy with the old text after a while is not waited for
      if (working && performance.now() - working > 1000) { took = Math.max(took, performance.now() - working); engine.restart(); unfinished = true; }
      working = 0;
      const last = items.indexOf(target);
      const part = last >= 0 && !changed && !items.slice(0, last + 1).some(it => CHANCE.test(it.code || ''));
      const next = items.findIndex((it, k) => k > last && it.kind === 'block');
      const end = part && next > 0 ? next : items.length;
      const start = part && !unfinished && place <= last ? place : 0;
      unfinished = true;
      const current = () => mine === turn;
      // a page with saved results keeps them up to the first change, unless chance plays a part
      let from = start;
      if (adopted && !part && !run.all) {
        const k = items.findIndex(it => it.kind === 'block' && it.code !== it.original);
        if (k > 0 && !items.some(it => CHANCE.test(it.code || ''))) from = k;
      }
      stale(from, end);
      const began = performance.now(), warm = engine.started();
      if (warm) setTimeout(() => { if (current() && busy) say('Running…', 'busy'); }, 400);
      else say('Starting Galileo…', 'busy');
      let busy = true, t0 = began;
      try {
        await mathLibs();
        if (!start) { place = 0; await engine.reset(); }
        t0 = performance.now();
        if (current()) working = t0;
        if (current() && !warm) say('Running…', 'busy');
        const explain = /^(off|brief|teach)$/.test(settings.explain) ? settings.explain : 'off';
        if (!start) await engine.run(`explain = "${explain}";`);
        // values whose names are not set yet wait for the end of the document
        const waiting = [], known = new Set(items.slice(0, start).flatMap(it => it.kind === 'block' ? assigned(it.code) : []));
        // worked out as an assignment, so that ans stays the last result of the blocks
        const value = async (it, k) => {
          it.replies[k] = await engine.run('gd_value = ' + it.exprs[k]);
          if (current() && it.exprs.every((_, j) => it.replies[j])) showValue(it);
        };
        const ahead = new Set(items.flatMap(it => it.kind === 'block' ? assigned(it.code) : []));
        for (const [i, it] of items.entries()) {
          if (!current()) return;
          if (i < start) continue;
          if (i >= end) break;
          place = i + 1;
          if (it.kind === 'value') {
            it.replies = [];
            for (const [k, x] of it.exprs.entries()) {
              if (names(x).some(n => ahead.has(n) && !known.has(n))) { if (!part) waiting.push([it, k]); }
              else if (i >= from || it.exprs.length > 1) await value(it, k);
            }
            continue;
          }
          for (const n of assigned(it.code)) known.add(n);
          const t1 = performance.now(), slow = setTimeout(() => { if (current() && i >= from) markAs(it, 'Calculating…'); }, 200);
          let reply;
          try { reply = it.code.trim() ? await engine.run(it.code) : {}; } finally { clearTimeout(slow); }
          if (!current()) return;
          const ms = performance.now() - t1;
          const key = JSON.stringify(reply);
          if (i >= from && key !== it.shown) {
            const box = el('div');
            await render(reply, box);
            if (!current()) return;
            it.out.replaceChildren(...box.childNodes);
            it.shown = key;
          }
          it.out.classList.remove('stale');
          if (i >= from) {
            if (reply.error) markAs(it, 'Error', 'bad');
            else markAs(it, it.code.trim() ? 'Calculated' + seconds(ms) : '', it.code.trim() && 'ok');
          }
        }
        for (const [it, k] of waiting) {
          await value(it, k);
          if (!current()) return;
        }
        if (!part) { took = performance.now() - t0; run.all = true; changed = false; }
        else for (const it of items) if (it.kind === 'value') it.out.classList.remove('wait');
        unfinished = false;
        say('');
      } catch (e) {
        if (!current()) return;
        for (const it of items) if (it.mark && it.out.classList.contains('stale')) markAs(it, 'Not calculated');
        if (e.message === 'stopped') say('Stopped.', 'run');
        else { engine.restart(); say('Galileo stopped unexpectedly (' + e.message + ').', 'run'); }
      } finally {
        if (current()) { busy = false; working = 0; }
      }
    }

    function adopt(explain) {
      adopted = true;
      settings = { explain };
      root.classList.add('gd-saved');
      for (const c of root.querySelectorAll('.cell, ' + VALUES)) {
        if (!c.matches('.cell')) { items.push({ ...valueItem(c), saved: c.textContent }); continue; }
        const out = c.querySelector('.out');
        out.classList.add('gg-out');
        // the page's own bar only keeps the place until this one is there
        c.replaceWith(makeBlock(c.querySelector('pre.code').textContent, -1, c.classList.contains('hide'), out));
      }
      root.append(bar);
      say('');
      fit();
    }

    return {
      get text() { return text; },
      get title() { const h = body.querySelector('h1'); return settings.title || (h && h.textContent) || ''; },
      // show and run a text; `where` is the address it came from
      async open(t, where) {
        from = where || opts.from || null;
        say('');
        await show(t);
        await run();
      },
      // the same document with its text changed
      update(t) { later(async () => { await show(t); await run(); }, 600); },
      run: () => run(), fit, adopt,
      stop: () => engine.restart(),
    };
  }

  // <div data-galileo="notes.md"> and <script type="text/markdown" class="galileo">
  function pageDocuments() {
    for (const e of document.querySelectorAll('[data-galileo], script[type="text/markdown"].galileo')) {
      const file = e.dataset.galileo, box = file ? e : el('div');
      if (e.tagName === 'SCRIPT') e.replaceWith(box);
      const src = file && new URL(file, document.baseURI).href;
      const doc = makeDocument(box, { from: src || document.baseURI });
      (async () => {
        if (!file) return doc.open(unindent(e.textContent));
        const r = await fetch(src).catch(() => null);
        if (!r || !r.ok) throw new Error(location.protocol === 'file:'
          ? 'A page opened from disk cannot read ' + file + '. Put the text in the page itself, in <script type="text/markdown" class="galileo">.'
          : 'Could not load ' + file + '.');
        return doc.open(await r.text());
      })().catch(err => box.append(el('p', '', err.message)));
    }
  }
  // text written in an indented page: take off what every line starts with
  function unindent(t) {
    const lines = t.replace(/^\s*\n/, '').replace(/\s+$/, '').split('\n');
    const by = Math.min(...lines.filter(l => l.trim()).map(l => /^[ \t]*/.exec(l)[0].length));
    return lines.map(l => l.slice(by)).join('\n') + '\n';
  }

  function init() {
    addCss();
    pageDocuments();
    const found = document.querySelectorAll('pre.galileo, code.galileo:not(pre code)');
    found.forEach(makeCell);
    const auto = cells.filter(c => c.autorun);
    if (auto.length) {
      (async () => { for (const c of auto) await runCell(c); })();
    } else if (cells.length) {
      shared.start().catch(() => {}); // warm up, so the first Run is quick
    }
  }

  window.Galileo = {
    version: 1,
    run: code => run(code),
    render: (reply, element) => render(reply, element),
    restart,
    reset,
    document: makeDocument,
  };
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', init);
  else init();
})();
