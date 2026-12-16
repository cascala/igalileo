// Reruns a bar check in the visitor's browser: a fresh Galileo engine for every run.
let module = null;
const enc = new TextEncoder(), dec = new TextDecoder();
onmessage = async ({ data: { job, code } }) => {
  try {
    module = module || await WebAssembly.compileStreaming(fetch('galileo.wasm'));
    const e = (await WebAssembly.instantiate(module, {})).exports;
    const run = src => {
      const b = enc.encode(src), p = e.galileo_alloc(b.length);
      new Uint8Array(e.memory.buffer, p, b.length).set(b);
      const n = e.galileo_execute(p, b.length);
      return JSON.parse(dec.decode(new Uint8Array(e.memory.buffer, e.galileo_reply_ptr(), n)));
    };
    e.galileo_seed(BigInt(Math.floor(Math.random() * 2 ** 31)));
    run('explain = "off";');
    const r = run(code);
    const outputs = (r.outputs || []).filter(o => !o.notes).map(o => o.text != null ? o.text : (o.data && o.data['text/plain']) || '(a picture)');
    const last = (outputs[outputs.length - 1] || '').trim();
    const verdict = r.error ? 'error' : last === 'true' ? 'holds' : last === 'false' ? 'fails' : 'value';
    postMessage({ job, outputs, verdict, error: r.error ? `${r.error.ename}: ${r.error.evalue}` : null });
  } catch (err) {
    postMessage({ job, outputs: [], verdict: 'error', error: String(err && err.message || err) });
  }
};
