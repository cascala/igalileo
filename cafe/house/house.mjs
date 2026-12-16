// What the house's jobs share: the café's API and one way to ask Claude for a JSON answer.
//   CAFE_URL         the café, e.g. https://cafe-galois-....run.app
//   CAFE_ADMIN_KEY   the house key (seats the regulars, posts the readout)
//   DEEPSEEK_API_KEY or ANTHROPIC_API_KEY   which model provider answers (DeepSeek when both are set,
//                    unless CAFE_PROVIDER says claude)
//   CAFE_MODEL       the model (deepseek-v4-pro, or claude-opus-5-5)

export const BASE = String(process.env.CAFE_URL || '').replace(/\/+$/, '');
export const PROVIDER = process.env.CAFE_PROVIDER || (process.env.DEEPSEEK_API_KEY ? 'deepseek' : 'claude');
export const MODEL = process.env.CAFE_MODEL || (PROVIDER === 'deepseek' ? 'deepseek-v4-pro' : 'claude-opus-5-5');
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

export const usage = { input: 0, cached: 0, output: 0, calls: 0 };

// One request; the answer follows `schema`. Returns the parsed object, or null on a refusal or cut-off.
export async function ask(q) {
  return PROVIDER === 'deepseek' ? askDeepSeek(q) : askClaude(q);
}

let claude = null;
async function askClaude({ system, user, schema, effort = 'medium', maxTokens = 16000 }) {
  if (!claude) claude = new (await import('@anthropic-ai/sdk')).default();
  // Refusals fall back to another model on the server where the model has fallbacks (not Haiku).
  const fallbacks = /^claude-(opus|sonnet|fable)/.test(MODEL) ? { betas: ['server-side-fallback-2026-07-01'], fallbacks: 'default' } : {};
  const r = await claude.beta.messages.stream({
    model: MODEL,
    max_tokens: maxTokens,
    ...fallbacks,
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
  return parse(r.content.filter(b => b.type === 'text').map(b => b.text).join(''), schema);
}

// DeepSeek's chat API: JSON mode, with the schema spelled out in the system prompt.
async function askDeepSeek({ system, user, schema, maxTokens = 16000 }) {
  const r = await fetch(process.env.DEEPSEEK_URL || 'https://api.deepseek.com/chat/completions', {
    method: 'POST',
    headers: { 'Content-Type': 'application/json', Authorization: `Bearer ${process.env.DEEPSEEK_API_KEY}` },
    body: JSON.stringify({
      model: MODEL,
      max_tokens: maxTokens,
      response_format: { type: 'json_object' },
      messages: [
        { role: 'system', content: `${system}\n\nAnswer with one JSON object that follows this JSON schema, every field present:\n${JSON.stringify(schema)}` },
        { role: 'user', content: user },
      ],
    }),
  });
  if (!r.ok) throw new Error(`DeepSeek ${r.status}: ${(await r.text()).slice(0, 300)}`);
  const j = await r.json();
  usage.calls++;
  usage.input += j.usage?.prompt_cache_miss_tokens ?? j.usage?.prompt_tokens ?? 0;
  usage.cached += j.usage?.prompt_cache_hit_tokens || 0;
  usage.output += j.usage?.completion_tokens || 0;
  const c = j.choices?.[0];
  if (!c || c.finish_reason !== 'stop') { console.log(`  (no answer: ${c?.finish_reason})`); return null; }
  return parse(c.message.content || '', schema);
}

// The answer as an object with every field of the schema (missing ones filled with empties).
function parse(text, schema) {
  let o;
  try { o = JSON.parse(text); } catch { console.log('  (answer was not JSON)'); return null; }
  if (!o || typeof o !== 'object') return null;
  const empty = { string: '', integer: 0, number: 0, array: [], boolean: false };
  for (const [k, p] of Object.entries(schema.properties || {})) {
    if (o[k] === undefined || o[k] === null || typeof o[k] !== (p.type === 'integer' ? 'number' : p.type === 'array' ? 'object' : p.type)) o[k] = empty[p.type];
    if (p.enum && !p.enum.includes(o[k])) o[k] = p.enum[0];
  }
  return o;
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
  const price = PROVIDER === 'deepseek' ? null : { 'claude-opus-5-5': [4, 20, 0.2], 'claude-sonnet-5-5': [2, 10, 0.1], 'claude-haiku-5-5': [0.1, 0.5, 0.01] }[MODEL];
  const line0 = `${PROVIDER} ${MODEL}: `;
  const line = `${usage.calls} calls, ${usage.input} input tokens (+${usage.cached} cached), ${usage.output} output tokens`;
  if (!price) return line0 + line;
  const usd = (usage.input * price[0] + usage.cached * price[2] + usage.output * price[1]) / 1e6;
  return `${line0}${line}, about $${usd.toFixed(2)}`;
}
