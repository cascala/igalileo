// Runs the landing page's examples through the WebAssembly engine and writes their results
// next to the page, so it shows real answers before its own engine has loaded.
//
//   node lite/landing.mjs galileo.wasm site/landing/demos.json site/landing/baked.js
import fs from 'node:fs';
const [wasmPath, demosPath, outPath] = process.argv.slice(2);
const { instance } = await WebAssembly.instantiate(fs.readFileSync(wasmPath), {});
const e = instance.exports, enc = new TextEncoder(), dec = new TextDecoder();
const run = code => {
  const b = enc.encode(code), p = e.galileo_alloc(b.length);
  new Uint8Array(e.memory.buffer, p, b.length).set(b);
  const n = e.galileo_execute(p, b.length);
  return JSON.parse(dec.decode(new Uint8Array(e.memory.buffer, e.galileo_reply_ptr(), n)));
};
// keep what the page shows: the answer, its LaTeX, a picture, the notes
const slim = reply => ({
  error: reply.error,
  outputs: (reply.outputs || []).map(o => {
    if (!o.data) return o;
    const d = {};
    for (const k of ['text/plain', 'text/latex', 'image/svg+xml']) if (o.data[k] != null) d[k] = o.data[k];
    if (d['image/svg+xml']) delete d['text/plain'];
    return o.notes ? { data: d, notes: true } : { data: d };
  })
});
const demos = JSON.parse(fs.readFileSync(demosPath, 'utf8'));
const baked = {};
const failed = [];
const keep = (key, code) => { const r = run(code); if (r.error) failed.push(`${code}: ${r.error}`); baked[key] = slim(r); };
for (const code of [...demos.round, ...demos.facts, demos.tool]) keep(code, code);
for (const level of ['off', 'brief', 'teach']) { run(`explain = "${level}"`); keep('explain:' + level, demos.explain); }
e.galileo_reset();
for (const h of demos.hero) keep(h.code, h.code);
if (failed.length) { console.error('landing page examples failed:\n  ' + failed.join('\n  ')); process.exit(1); }
fs.writeFileSync(outPath, 'window.GALILEO_LANDING=' + JSON.stringify({ demos, baked }).replace(/</g, '\\u003c') + ';\n');
console.log(`landing page: ${Object.keys(baked).length} results, ${fs.statSync(outPath).size} bytes`);
