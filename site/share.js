/* Share links for Galileo sessions.
 *
 *   GalileoShare.encode(["x = 3", "x + 7"])  -> Promise<"z1a.…">   (goes after "#s=" in a link)
 *   GalileoShare.decode("z1a.…")             -> Promise<{ entries } | { error }>
 *   GalileoShare.link(base, entries)         -> Promise<url>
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
  window.GalileoShare = { encode, decode, link, fromLocation, MESSAGES, LONG: 6000 };
})();
