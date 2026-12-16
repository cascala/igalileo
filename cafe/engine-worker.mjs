// One check in a fresh Galileo engine. Sends back the shown values (not the notes) and any error.
import { parentPort, workerData } from 'node:worker_threads';

const { module, code, seed } = workerData;
const e = new WebAssembly.Instance(module, {}).exports;
const enc = new TextEncoder(), dec = new TextDecoder();
const run = src => {
  const b = enc.encode(src), p = e.galileo_alloc(b.length);
  new Uint8Array(e.memory.buffer, p, b.length).set(b);
  const n = e.galileo_execute(p, b.length);
  return JSON.parse(dec.decode(new Uint8Array(e.memory.buffer, e.galileo_reply_ptr(), n)));
};
const MAX = 2000;
const shown = o => {
  if (o.text != null) return o.text;
  const d = o.data || {};
  if (d['text/plain'] != null) return d['text/plain'];
  return d['image/svg+xml'] || d['image/png'] ? '(a picture)' : '';
};

e.galileo_seed(BigInt(seed));
run('explain = "off";');
const r = run(code);
let size = 0;
const outputs = [];
for (const o of (r.outputs || []).filter(o => !o.notes)) {
  let t = shown(o);
  if (size + t.length > MAX) t = t.slice(0, Math.max(0, MAX - size)) + ' …';
  size += t.length;
  outputs.push(t);
  if (size >= MAX) break;
}
parentPort.postMessage({ outputs, error: r.error || null });
