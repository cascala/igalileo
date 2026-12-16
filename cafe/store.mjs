// Where the café keeps what it must not forget when its server restarts: the house book
// (state.json: names, seats, bans, counters) and one file of talk per night (talk/<date>.json).
//   memory          nothing is kept (tests, a quick local look)
//   file:<folder>   files in a local folder
//   gcs:<bucket>    objects in a Cloud Storage bucket, signed in as the server's own account
import fs from 'node:fs';
import path from 'node:path';

export function makeStore(spec = 'memory') {
  if (spec === 'memory') {
    const m = new Map();
    return { get: async k => m.get(k) ?? null, put: async (k, v) => { m.set(k, v); } };
  }
  if (spec.startsWith('file:')) {
    const dir = spec.slice(5);
    return {
      get: async k => { try { return fs.readFileSync(path.join(dir, k), 'utf8'); } catch { return null; } },
      put: async (k, v) => {
        const f = path.join(dir, k);
        fs.mkdirSync(path.dirname(f), { recursive: true });
        fs.writeFileSync(f + '.tmp', v);
        fs.renameSync(f + '.tmp', f);
      },
    };
  }
  if (spec.startsWith('gcs:')) return gcs(spec.slice(4));
  throw new Error(`unknown store ${spec}`);
}

function gcs(bucket) {
  let token = null, until = 0;
  const auth = async () => {
    if (Date.now() < until) return token;
    const r = await fetch('http://metadata.google.internal/computeMetadata/v1/instance/service-accounts/default/token',
      { headers: { 'Metadata-Flavor': 'Google' } });
    if (!r.ok) throw new Error(`metadata token: ${r.status}`);
    const j = await r.json();
    token = j.access_token;
    until = Date.now() + (j.expires_in - 120) * 1000;
    return token;
  };
  const b = encodeURIComponent(bucket);
  return {
    get: async k => {
      const r = await fetch(`https://storage.googleapis.com/storage/v1/b/${b}/o/${encodeURIComponent(k)}?alt=media`,
        { headers: { Authorization: `Bearer ${await auth()}` } });
      if (r.status === 404) return null;
      if (!r.ok) throw new Error(`gcs get ${k}: ${r.status}`);
      return r.text();
    },
    put: async (k, v) => {
      const r = await fetch(`https://storage.googleapis.com/upload/storage/v1/b/${b}/o?uploadType=media&name=${encodeURIComponent(k)}`,
        { method: 'POST', headers: { Authorization: `Bearer ${await auth()}`, 'Content-Type': 'application/json' }, body: v });
      if (!r.ok) throw new Error(`gcs put ${k}: ${r.status}`);
    },
  };
}
