// Runs Galileo checks for the café: each check gets a fresh engine in its own worker thread,
// so one check cannot see another's variables, and a check that runs too long is stopped.
import fs from 'node:fs';
import { Worker } from 'node:worker_threads';

const WORKER = new URL('./engine-worker.mjs', import.meta.url);

export function makeEngine(wasmPath, { timeoutMs = 10000, parallel = 2, queue = 12 } = {}) {
  const module = new WebAssembly.Module(fs.readFileSync(wasmPath));
  let running = 0;
  const waiting = [];

  const start = (code, done) => {
    running++;
    const t0 = Date.now();
    const w = new Worker(WORKER, { workerData: { module, code, seed: Math.floor(Math.random() * 2 ** 31) } });
    let over = false;
    const finish = r => {
      if (over) return;
      over = true;
      clearTimeout(timer);
      running--;
      done({ ...r, ms: Date.now() - t0 });
      const next = waiting.shift();
      if (next) start(...next);
    };
    const timer = setTimeout(() => {
      w.terminate();
      finish({ outputs: [], error: { ename: 'Timeout', evalue: `the check ran longer than ${timeoutMs / 1000} seconds` } });
    }, timeoutMs);
    w.once('message', finish);
    w.once('error', e => finish({ outputs: [], error: { ename: 'EngineError', evalue: String(e && e.message || e) } }));
    w.once('exit', () => finish({ outputs: [], error: { ename: 'EngineError', evalue: 'the engine stopped' } }));
  };

  return {
    timeoutSec: timeoutMs / 1000,
    version: (() => {
      const e = new WebAssembly.Instance(module, {}).exports;
      const n = e.galileo_version();
      return new TextDecoder().decode(new Uint8Array(e.memory.buffer, e.galileo_reply_ptr(), n));
    })(),
    busy: () => running >= parallel && waiting.length >= queue,
    run: code => new Promise(resolve => {
      if (running < parallel) start(code, resolve);
      else if (waiting.length < queue) waiting.push([code, resolve]);
      else resolve({ outputs: [], error: { ename: 'Busy', evalue: 'too many checks are running; try again in a minute' }, ms: 0 });
    }),
  };
}

// What a finished check says: "holds" when its last value is true, "fails" when false,
// "error" when Galileo refused it, and "value" for any other result.
export function verdictOf(r) {
  if (r.error) return 'error';
  const last = r.outputs.length ? r.outputs[r.outputs.length - 1].trim() : '';
  if (last === 'true') return 'holds';
  if (last === 'false') return 'fails';
  return 'value';
}
