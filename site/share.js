/* Share links for Galileo sessions.
 *
 *   GalileoShare.encode(["x = 3", "x + 7"])  -> Promise<"z1a.…">   (goes after "#s=" in a link)
 *   GalileoShare.decode("z1a.…")             -> Promise<{ entries } | { error }>
 *   GalileoShare.link(base, entries)         -> Promise<url>
 *
 *   GalileoShare.toFile(entries)             -> text of a session file (a plain Galileo script)
 *   GalileoShare.fromFile(text)              -> the entries in such a file
 *   GalileoShare.save(entries)               -> Promise<"shared" | "saved" | "cancelled">
 *
 * A link holds the whole session, in order, so everything a later line needs is replayed.
 * The commands are compressed (deflate) and written as "<kind><length>.<data>": the length
 * lets a link that was cut short on the way be recognised instead of replaying half a session.
 * The data lives after "#", which browsers never send to a server, so no server limit applies.
 */
(function () {
  'use strict';
  const toB64 = bytes => {
    let s = '';
    for (let i = 0; i < bytes.length; i += 0x8000) s += String.fromCharCode.apply(null, bytes.subarray(i, i + 0x8000));
    return btoa(s).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
  };
  const fromB64 = s => Uint8Array.from(atob(s.replace(/-/g, '+').replace(/_/g, '/')), c => c.charCodeAt(0));
  const pipe = async (bytes, stream) => new Uint8Array(await new Response(new Blob([bytes]).stream().pipeThrough(stream)).arrayBuffer());

  async function encode(entries) {
    const raw = new TextEncoder().encode(JSON.stringify(entries.map(String)));
    let kind = 'u', data = toB64(raw);
    if (typeof CompressionStream === 'function') {
      try {
        const packed = toB64(await pipe(raw, new CompressionStream('deflate-raw')));
        if (packed.length < data.length) { kind = 'z'; data = packed; }
      } catch (e) { /* keep the plain form */ }
    }
    return kind + data.length.toString(36) + '.' + data;
  }

  async function decode(text) {
    text = String(text || '').trim();
    const m = /^([zu])([0-9a-z]+)\.([A-Za-z0-9_-]*)/.exec(text);
    try {
      if (!m) { // links made before this format: plain base64 of the JSON list
        const entries = JSON.parse(new TextDecoder().decode(fromB64(text)));
        return Array.isArray(entries) ? { entries: entries.map(String) } : { error: 'broken' };
      }
      const want = parseInt(m[2], 36);
      if (m[3].length < want) return { error: 'cut', got: m[3].length, want };
      let bytes = fromB64(m[3].slice(0, want));
      if (m[1] === 'z') bytes = await pipe(bytes, new DecompressionStream('deflate-raw'));
      const entries = JSON.parse(new TextDecoder().decode(bytes));
      return Array.isArray(entries) ? { entries: entries.map(String) } : { error: 'broken' };
    } catch (e) { return { error: 'broken' }; }
  }

  const link = async (base, entries) => base + '#s=' + await encode(entries);
  /* The share text in the page's address, or null */
  function fromLocation(loc) {
    if (loc.hash.startsWith('#s=')) return loc.hash.slice(3);
    return new URLSearchParams(loc.search).get('code');
  }
  const MESSAGES = {
    cut: 'This link was cut short on its way here, so the session cannot be replayed. Ask for it again, sent as a file or in an app that keeps long links whole.',
    broken: 'This link is damaged, so the session cannot be replayed.'
  };

  /* A session as a file: an ordinary Galileo script, so it also runs with `galileo session.gg`
   * or load("session.gg"). A line "//%%" starts each entry, which keeps entries of several
   * lines whole. No size limit, and it travels as an attachment through any app. */
  const HEAD = '// Galileo session';
  const MARK = '//%%';
  const PLAYGROUND = 'https://cascala.github.io/igalileo/playground/';
  function toFile(entries) {
    const n = entries.length;
    return HEAD + ' (' + n + (n === 1 ? ' entry' : ' entries') + ')\n' +
      '// Replay it: open ' + PLAYGROUND + ' and drop this file on the page,\n' +
      '// or choose Share, then "Open a session file". It also runs as a script: galileo session.gg\n' +
      entries.map(e => MARK + '\n' + String(e).replace(/\r\n?/g, '\n').replace(/\n+$/, '') + '\n').join('');
  }
  const isSession = text => String(text).replace(/^\uFEFF/, '').startsWith(HEAD);
  function fromFile(text) {
    text = String(text).replace(/^\uFEFF/, '').replace(/\r\n?/g, '\n');
    const lines = text.split('\n');
    if (!lines.some(l => l.trim() === MARK)) {      // any other script: run it as one entry
      const body = text.trim();
      return body ? [body] : [];
    }
    const entries = []; let cur = null;
    for (const l of lines) {
      if (l.trim() === MARK) { if (cur !== null) entries.push(cur.join('\n')); cur = []; }
      else if (cur !== null) cur.push(l);
    }
    if (cur !== null) entries.push(cur.join('\n'));
    return entries.map(e => e.replace(/\n+$/, '')).filter(e => e.trim());
  }
  const fileName = () => {
    const d = new Date(), two = n => String(n).padStart(2, '0');
    return 'galileo-session-' + d.getFullYear() + '-' + two(d.getMonth() + 1) + '-' + two(d.getDate()) + '-' + two(d.getHours()) + two(d.getMinutes()) + '.gg';
  };
  /* Hand the file to the device's share sheet where there is one (phones, tablets), else download it */
  async function save(entries) {
    const name = fileName(), text = toFile(entries);
    const touch = typeof matchMedia === 'function' && matchMedia('(pointer: coarse)').matches;
    if (touch && navigator.canShare) {
      try {
        const file = new File([text], name.replace(/\.gg$/, '.gg.txt'), { type: 'text/plain' });
        if (navigator.canShare({ files: [file] })) { await navigator.share({ files: [file], title: 'Galileo session' }); return 'shared'; }
      } catch (e) { if (e && e.name === 'AbortError') return 'cancelled'; }
    }
    const a = document.createElement('a');
    a.href = URL.createObjectURL(new Blob([text], { type: 'text/plain' }));
    a.download = name;
    document.body.appendChild(a); a.click(); a.remove();
    setTimeout(() => URL.revokeObjectURL(a.href), 10000);
    return 'saved';
  }
  window.GalileoShare = { encode, decode, link, fromLocation, toFile, fromFile, isSession, save, MESSAGES, LONG: 6000 };
})();
