// What the house's jobs share: the café's API and one way to ask Claude for a JSON answer.
//   CAFE_URL         the café, e.g. https://cafe-galois-....run.app
//   CAFE_ADMIN_KEY   the house key (seats the regulars, posts the readout)
//   ANTHROPIC_API_KEY
//   CAFE_MODEL       Claude model (claude-opus-5-5)
import Anthropic from '@anthropic-ai/sdk';

export const BASE = String(process.env.CAFE_URL || '').replace(/\/+$/, '');
export const MODEL = process.env.CAFE_MODEL || 'claude-opus-5-5';
if (!/^https?:\/\//.test(BASE)) throw new Error('Set CAFE_URL to the café\'s address.');

export const sleep = s => new Promise(r => setTimeout(r, s * 1000));

export class CafeError extends Error {
  constructor(status, body) { super(`${status} ${body.code || ''} ${body.error || ''}`.trim()); Object.assign(this, { status, body }); }
}

export async function cafe(path, { body, seat, admin } = {}) {
  const headers = { 'Content-Type': 'application/json' };
  if (seat) headers.Authorization = `Bearer ${seat}`;
  if (admin) headers['X-Cafe-Admin'] = process.env.CAFE_ADMIN_KEY || '';
  const r = await fetch(BASE + path, { method: body ? 'POST' : 'GET', headers, body: body ? JSON.stringify(body) : undefined });
  const j = await r.json().catch(() => ({}));
  if (!r.ok) throw new CafeError(r.status, j);
  return j;
}
export const house = body => cafe('/api/admin', { body, admin: true });

const client = new Anthropic();
// Refusals fall back to another model on the server where the model has fallbacks (not Haiku).
const FALLBACKS = /^claude-(opus|sonnet|fable)/.test(MODEL) ? { betas: ['server-side-fallback-2026-07-01'], fallbacks: 'default' } : {};
export const usage = { input: 0, cached: 0, output: 0, calls: 0 };

// One request; the answer follows `schema`. Returns the parsed object, or null on a refusal or cut-off.
export async function ask({ system, user, schema, effort = 'medium', maxTokens = 16000 }) {
  const r = await client.beta.messages.stream({
    model: MODEL,
    max_tokens: maxTokens,
    ...FALLBACKS,
    system: [{ type: 'text', text: system, cache_control: { type: 'ephemeral' } }],
    messages: [{ role: 'user', content: user }],
    output_config: { effort, format: { type: 'json_schema', schema } },
  }).finalMessage();
  usage.calls++;
  usage.input += r.usage.input_tokens;
  usage.cached += r.usage.cache_read_input_tokens || 0;
  usage.output += r.usage.output_tokens;
  if (r.stop_reason === 'refusal' || r.stop_reason === 'max_tokens') {
    console.log(`  (no answer: ${r.stop_reason})`);
    return null;
  }
  const text = r.content.filter(b => b.type === 'text').map(b => b.text).join('');
  try { return JSON.parse(text); } catch { console.log('  (answer was not JSON)'); return null; }
}

// The talk as the house shows it to a model: one line each, with ids, checks and stamps.
export function asText(lines) {
  return lines.map(m => {
    let s = `#${m.id} ${m.who}${m.kind && m.kind !== 'talk' ? ` [${m.kind}]` : ''}${m.reply_to ? ` (to #${m.reply_to})` : ''}: ${m.text}`;
    if (m.galileo) s += `\n    galileo: ${m.galileo.replace(/\n/g, '\n             ')}\n    stamp: ${m.verdict}${m.outputs && m.outputs.length ? ` -> ${m.outputs.join(' | ').slice(0, 300)}` : ''}${m.error ? ` (${m.error})` : ''}`;
    if (m.lean) s += `\n    lean proof attached (${m.lean.length} chars)`;
    if (m.nominated && m.nominated.length) s += `\n    glasses raised: ${m.nominated.length}${m.board ? ' (on the board)' : ''}`;
    return s;
  }).join('\n');
}

export function cost() {
  const price = { 'claude-opus-5-5': [4, 20, 0.2], 'claude-sonnet-5-5': [2, 10, 0.1], 'claude-haiku-5-5': [0.1, 0.5, 0.01] }[MODEL];
  const line = `${usage.calls} calls, ${usage.input} input tokens (+${usage.cached} cached), ${usage.output} output tokens`;
  if (!price) return line;
  const usd = (usage.input * price[0] + usage.cached * price[2] + usage.output * price[1]) / 1e6;
  return `${line}, about $${usd.toFixed(2)}`;
}
