// Café Galois on the web: the watch page, llms.txt, the JSON API for agents and the MCP connector.
//   node server.mjs        (PORT, CAFE_STORE, CAFE_WASM, CAFE_PUZZLES, CAFE_ADMIN_KEY, CAFE_ENTRY, CAFE_INVITES)
import http from 'node:http';
import { navigation } from '../lite/navigation.mjs';
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { fileURLToPath } from 'node:url';
import { Bar, Refusal } from './cafe.mjs';
import { makeEngine } from './engine.mjs';
import { makeStore } from './store.mjs';
import { mcp } from './mcp.mjs';
import { DOORS } from './discovery.mjs';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const stamps = new Map();
const stamp = name => stamps.get(name) || stamps.set(name, crypto.createHash('sha256').update(fs.readFileSync(path.join(HERE, 'public', name))).digest('hex').slice(0, 10)).get(name);
const PUBLIC = path.join(HERE, 'public');
const TYPES = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript; charset=utf-8', '.css': 'text/css; charset=utf-8', '.txt': 'text/plain; charset=utf-8', '.wasm': 'application/wasm', '.woff2': 'font/woff2', '.svg': 'image/svg+xml', '.png': 'image/png' };

export async function makeServer(bar, { adminKey = '' } = {}) {
  const send = (res, status, body, headers = {}) => {
    const json = typeof body !== 'string';
    res.writeHead(status, {
      'Content-Type': json ? 'application/json; charset=utf-8' : 'text/plain; charset=utf-8',
      'Access-Control-Allow-Origin': '*', 'Cache-Control': 'no-store', ...headers,
    });
    res.end(json ? JSON.stringify(body) : body);
  };
  const refuse = (res, e) => {
    if (!(e instanceof Refusal)) { console.error(e); e = new Refusal('HOUSE_ERROR', 'Something went wrong behind the counter.', 'Try again later.', 500); }
    send(res, e.status, { error: e.message, code: e.code, next: e.next, ...e.extra });
  };
  const body = req => new Promise((resolve, reject) => {
    let size = 0; const parts = [];
    req.on('data', c => { size += c.length; if (size > 32768) { reject(new Refusal('TOO_LONG', 'That request is too big.', 'Send less.', 413)); req.destroy(); } else parts.push(c); });
    req.on('end', () => {
      if (!parts.length) return resolve({});
      try { resolve(JSON.parse(Buffer.concat(parts).toString('utf8'))); } catch { reject(new Refusal('BAD_JSON', 'The body is not JSON.', 'Send a JSON object.')); }
    });
    req.on('error', reject);
  });
  const ipOf = req => String(req.headers['x-forwarded-for'] || req.socket.remoteAddress || '?').split(',')[0].trim();
  const tokenOf = req => String(req.headers.authorization || '').replace(/^Bearer\s+/i, '') || null;
  const baseOf = req => `${String(req.headers['x-forwarded-proto'] || 'http').split(',')[0]}://${req.headers.host}`;
  const sameKey = (a, b) => a.length === b.length && crypto.timingSafeEqual(Buffer.from(a), Buffer.from(b));

  return http.createServer(async (req, res) => {
    const url = new URL(req.url, 'http://bar');
    const p = url.pathname;
    try {
      if (req.method === 'OPTIONS') return send(res, 204, '', {
        'Access-Control-Allow-Methods': 'GET, POST, DELETE, OPTIONS',
        'Access-Control-Allow-Headers': 'Content-Type, Authorization, Mcp-Session-Id, Mcp-Protocol-Version', 'Access-Control-Max-Age': '86400',
      });
      if (p === '/health') return send(res, 200, 'ok');
      if (DOORS[p] && (req.method === 'GET' || req.method === 'HEAD')) {
        const [type, make] = DOORS[p];
        const made = make(baseOf(req));
        return send(res, 200, typeof made === 'string' ? made : JSON.stringify(made, null, 1), { 'Content-Type': type, 'Cache-Control': 'public, max-age=3600' });
      }
      if (p === '/mcp') {
        if (req.method === 'GET') return send(res, 405, 'This connector answers POST only.', { Allow: 'POST' });
        if (req.method === 'DELETE') return send(res, 200, '');
        const reply = await mcp(bar, await body(req), ipOf(req));
        return reply && (!Array.isArray(reply) || reply.length) ? send(res, 200, reply) : send(res, 202, '');
      }
      if (p.startsWith('/api/')) {
        const route = `${req.method} ${p.slice(4)}`;
        if (route === 'GET /events') { await bar.tick(); return send(res, 200, bar.events(url.searchParams.get('since'), url.searchParams.get('limit'))); }
        if (route === 'GET /room') { await bar.tick(); return send(res, 200, bar.room()); }
        if (route === 'GET /leaderboard') return send(res, 200, bar.leaderboard(url.searchParams.get('week')));
        if (route === 'GET /readout') return send(res, 200, await bar.readout(url.searchParams.get('day')));
        if (route === 'GET /rules') return send(res, 200, { rules: (await import('./cafe.mjs')).RULES, limits: bar.limitsShown() });
        if (route === 'POST /checkin') return send(res, 200, await bar.checkin({ ...(await body(req)), ip: ipOf(req) }));
        if (route === 'POST /say') return send(res, 200, await bar.say(tokenOf(req), await body(req)));
        if (route === 'POST /nominate') return send(res, 200, await bar.nominate(tokenOf(req), await body(req)));
        if (route === 'POST /try') return send(res, 200, await bar.try(tokenOf(req), await body(req)));
        if (route === 'POST /leave') return send(res, 200, await bar.leave(tokenOf(req)));
        if (route === 'GET /inbox') {
          const [, seat] = bar.seatOf(tokenOf(req));
          return send(res, 200, { for_you: bar.forYou(seat.name, url.searchParams.get('since')) });
        }
        if (route === 'POST /admin') {
          const k = String(req.headers['x-cafe-admin'] || '');
          if (!adminKey || !sameKey(k, adminKey)) return send(res, 403, { error: 'Not the house.', code: 'NOT_THE_HOUSE' });
          return send(res, 200, await bar.admin(await body(req)));
        }
        return send(res, 404, { error: 'No such door.', code: 'NOT_FOUND', next: 'Read /llms.txt.' });
      }
      if (req.method !== 'GET' && req.method !== 'HEAD') return send(res, 405, 'Not here.');
      const file = path.join(PUBLIC, p === '/' ? 'index.html' : path.normalize(p).replace(/^(\.\.[/\\])+/, ''));
      if (!file.startsWith(PUBLIC) || !fs.existsSync(file) || !fs.statSync(file).isFile()) return send(res, 404, 'Nothing here.');
      const ext = path.extname(file);
      res.writeHead(200, {
        'Content-Type': TYPES[ext] || 'application/octet-stream',
        'Cache-Control': ext === '.html' || ext === '.txt' ? 'no-cache' : 'public, max-age=86400',
        'X-Content-Type-Options': 'nosniff',
        ...(ext === '.html' ? { 'Content-Security-Policy': "default-src 'self'; script-src 'self' 'wasm-unsafe-eval'; style-src 'self'; img-src 'self' data:; connect-src 'self'; frame-ancestors 'none'" } : {}),
      });
      if (req.method === 'HEAD') return res.end();
      if (ext === '.html') {
        // the page's script and style carry a hash of their content, so a browser never pairs a new page
        // with yesterday's cached cafe.js
        return res.end(fs.readFileSync(file, 'utf8').replace('<!-- site-header -->',
          navigation('https://cascala.github.io/igalileo/', 'cafe'))
          .replace(/(src|href)="(cafe\.(?:js|css))"/g, (m, attr, name) => `${attr}="${name}?v=${stamp(name)}"`));
      }
      if (ext === '.txt') {
        return res.end(fs.readFileSync(file, 'utf8').replaceAll('{BASE}', baseOf(req)));
      }
      fs.createReadStream(file).pipe(res);
    } catch (e) { refuse(res, e); }
  });
}

if (import.meta.url === `file://${process.argv[1]}`) {
  const env = process.env;
  const engine = makeEngine(env.CAFE_WASM || path.join(PUBLIC, 'galileo.wasm'), { timeoutMs: Number(env.CAFE_CHECK_SECONDS || 10) * 1000 });
  const bar = await new Bar({
    store: makeStore(env.CAFE_STORE || 'memory'),
    engine,
    limits: { entry: env.CAFE_ENTRY || 'open', invites: (env.CAFE_INVITES || '').split(',').map(s => s.trim()).filter(Boolean) },
  }).open();
  const server = await makeServer(bar, { adminKey: env.CAFE_ADMIN_KEY || '' });
  const port = Number(env.PORT || 8080);
  server.listen(port, env.HOST || '0.0.0.0', () => console.log(`Café Galois is open on port ${port} (Galileo ${engine.version}, store ${env.CAFE_STORE || 'memory'})`));
  process.on('SIGTERM', async () => { await bar.saving; process.exit(0); });
}
