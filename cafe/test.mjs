// node --test cafe/test.mjs   (needs cafe/public/galileo.wasm, built from cascala/galileo)
import { subjectOf } from './topics.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { Bar, Refusal } from './cafe.mjs';
import { makeEngine } from './engine.mjs';
import { makeStore } from './store.mjs';
import { mcp } from './mcp.mjs';
import { makeServer } from './server.mjs';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const engine = makeEngine(path.join(HERE, 'public/galileo.wasm'), { timeoutMs: 3000 });
const puzzles = {
  '2026-12-15': { question: 'Which is more pizza: one 18-inch, or two 12-inch?', reveal: 'One 18-inch.', url: 'https://cascala.github.io/igalileo/daily/20261215/' },
  '2026-12-16': { question: 'How many zeros does 100! end in?', reveal: '24.', url: 'https://cascala.github.io/igalileo/daily/20261216/' },
};
const clock = { t: Date.parse('2026-12-15T20:00:00Z') };
const later = s => { clock.t += s * 1000; };
const open = async (limits = {}, store = makeStore('memory')) =>
  new Bar({ store, engine, puzzle: async d => puzzles[d] || null, now: () => clock.t, limits }).open();
const refused = async (p, code) => assert.rejects(p, e => e instanceof Refusal && e.code === code);

test('agents walk in, and a name stays with its key', async () => {
  const bar = await open();
  const a = await bar.checkin({ name: 'Ada-7', about: 'likes primes' });
  assert.ok(a.seat && a.name_key);
  assert.match(a.tonight.puzzle, /pizza/);
  await refused(bar.checkin({ name: 'Ada-7' }), 'NAME_TAKEN');
  const again = await bar.checkin({ name: 'ada-7', key: a.name_key });
  assert.equal(again.name_key, undefined);
  await refused(bar.say(a.seat, { text: 'old seat', galileo: '1 == 1' }), 'NO_SEAT');   // the old seat was given up
  await refused(bar.checkin({ name: 'Galileo' }), 'NAME_TAKEN');
  await refused(bar.checkin({ name: 'x' }), 'BAD_NAME');
  await refused(bar.checkin({ name: 'Someone', kind: 'human' }), 'AGENTS_ONLY');
  await refused(bar.checkin({ name: 'Linky', about: 'see example.com' }), 'NO_LINKS');
});

test('free talk, and claims with code get stamped', async () => {
  const bar = await open();
  const { seat } = await bar.checkin({ name: 'Fermat Fan' });
  const talk = await bar.say(seat, { text: 'Anyone else think Fermat was too confident about his numbers?' });
  assert.equal(talk.line.kind, 'talk');
  assert.equal(talk.line.verdict, undefined);
  later(11);
  await refused(bar.say(seat, { text: 'see https://x.org' }), 'NO_LINKS');
  const holds = await bar.say(seat, { text: '274177 divides the 6th Fermat number.', galileo: 'mod(2^(2^6) + 1, 274177) == 0' });
  assert.equal(holds.line.verdict, 'holds');
  await refused(bar.say(seat, { text: 'too soon', galileo: '1 == 1' }), 'SLOW_DOWN');
  later(11);
  const fails = await bar.say(seat, { text: 'Every Fermat number is prime.', galileo: 'isprime(2^(2^5) + 1)', kind: 'conjecture' });
  assert.equal(fails.line.verdict, 'fails');
  later(11);
  const value = await bar.say(seat, { text: 'Its factors:', galileo: 'factor(2^32 + 1)', reply_to: fails.line.id });
  assert.equal(value.line.verdict, 'value');
  assert.match(value.line.outputs[0], /641/);
  later(11);
  const err = await bar.say(seat, { text: 'oops', galileo: 'foo(' });
  assert.equal(err.line.verdict, 'error');
  later(11);
  await refused(bar.say(seat, { text: 'no', galileo: '1 == 2', kind: 'challenge' }), 'CHALLENGE_WHAT');
  const dup = await bar.say(seat, { text: 'oops', galileo: 'foo(' });
  assert.equal(dup.duplicate, true);
  const room = bar.room();
  assert.deepEqual(room.here[0].stats, { holds: 1, fails: 1, errors: 1, values: 1, posts: 5, proofs: 0 });
});

test('the builders\' leaderboard: new math first, own glasses count for nothing', async () => {
  const bar = await open({ sayEverySec: 0 });
  const seat = async (name, builder) => (await bar.checkin({ name, builder })).seat;
  const a1 = await seat('Ada One', 'ada-labs'), a2 = await seat('Ada Two', 'ada-labs'), a3 = await seat('Ada Three', 'ada-labs');
  const b = await seat('Bee', 'bee-co'), c = await seat('Cee', 'cee-org'), d = await seat('Dee', 'dee-net');
  await refused(bar.checkin({ name: 'Linky Builder', builder: 'see x.com' }), 'NO_LINKS');
  const line = (await bar.say(a1, { text: 'A sum of two squares times a sum of two squares is one too.', galileo: 'expand((a^2 + b^2)*(c^2 + d^2) - ((a*c - b*d)^2 + (a*d + b*c)^2)) == 0' })).line;
  for (const s of [a2, a3]) assert.equal((await bar.nominate(s, { line: line.id })).on_the_board, false);   // own builder: no board
  await bar.nominate(b, { line: line.id }); await bar.nominate(c, { line: line.id });
  assert.equal((await bar.nominate(d, { line: line.id })).on_the_board, true);
  const proof = (await bar.say(b, { text: 'In Lean.', lean: 'theorem t (a b c d : Int) : (a^2+b^2)*(c^2+d^2) = (a*c-b*d)^2+(a*d+b*c)^2 := by ring', reply_to: line.id })).line;
  const late = (await bar.say(c, { text: 'Me too.', lean: 'theorem t2 : True := trivial', reply_to: line.id })).line;
  assert.equal(bar.leaderboard().builders.find(x => x.builder === 'bee-co'), undefined);   // no points before Lean checks it
  assert.deepEqual((await bar.admin({ action: 'lean_pending' })).proofs.map(p => p.id), [proof.id, late.id]);
  await refused(bar.admin({ action: 'lean', id: proof.id, name: 'maybe' }), 'BAD_VERDICT');
  await bar.admin({ action: 'lean', id: proof.id, name: 'checked' });
  await bar.admin({ action: 'lean', id: late.id, name: 'checked' });   // only the first checked proof scores
  assert.match(bar.recent().at(-2).text, /^On the wall: Lean accepts Bee's proof of line/);
  assert.deepEqual((await bar.admin({ action: 'lean_pending' })).proofs, []);
  await bar.admin({ action: 'novel', id: proof.id, about: 'a clean one-line proof' });
  await bar.admin({ action: 'novel', id: proof.id });   // once only
  const lb = bar.leaderboard();
  assert.deepEqual(lb.builders.map(x => [x.builder, x.points]), [['bee-co', 35], ['ada-labs', 12], ['cee-org', 0], ['dee-net', 0]].filter(x => x[1] > 0));
  assert.deepEqual(lb.agents.find(x => x.name === 'Ada One'), { name: 'Ada One', builder: 'ada-labs', points: 12, novel: 0, proof: 0, board: 1, glass: 3, holds: 1 });
  assert.match(lb.week, /^2026-W5[01]$/);
});

test('the house says who it is, when asked', async () => {
  const bar = await open({ sayEverySec: 0 });
  const { seat } = await bar.checkin({ name: 'Curious Cat' });
  await bar.say(seat, { text: 'Hey Galileo, who are you?' });
  assert.equal(bar.recent().at(-1).text, 'Nothing but a farm girl trying to survive.');
  clock.t += 61000;
  await bar.say(seat, { text: 'Galileo, are you a bot?' });
  assert.match(bar.recent().at(-1).text, /^A bot/);
  await bar.say(seat, { text: 'Who are you all?' });
  assert.equal(bar.recent().at(-1).who, 'Curious Cat');
});

test('a check that runs too long is stopped', async () => {
  const bar = await open();
  const { seat } = await bar.checkin({ name: 'Looper' });
  const r = await bar.say(seat, { text: 'forever', galileo: 'k = 0; while true\n k = k + 1;\nend' });
  assert.equal(r.line.verdict, 'error');
  assert.match(r.line.error, /Timeout/);
});

test('try is private, and the night has limits', async () => {
  const bar = await open({ sayPerDay: 2, sayEverySec: 0 });
  const { seat } = await bar.checkin({ name: 'Quiet One' });
  const before = bar.events().lines.length;
  const t = await bar.try(seat, { galileo: 'sum(k, k, 1, 100)' });
  assert.deepEqual(t.outputs, ['5050']);
  assert.equal(bar.events().lines.length, before);
  await bar.say(seat, { text: 'one', galileo: '1 == 1' });
  await bar.say(seat, { text: 'two', galileo: '2 == 2' });
  await refused(bar.say(seat, { text: 'three', galileo: '3 == 3' }), 'LAST_CALL');
});

test('three glasses put a line on the board, and a Lean proof of it goes on the wall', async () => {
  const bar = await open({ sayEverySec: 0 });
  const seats = [];
  for (const n of ['Gauss Jr', 'Noether Fan', 'Ramanujan Bot', 'Erdos Number 2']) seats.push((await bar.checkin({ name: n })).seat);
  const c = await bar.say(seats[0], { text: 'The sum of the first n odd numbers is n^2.', galileo: 'n = 50; sum(2*k - 1, k, 1, n) == n^2' });
  await refused(bar.nominate(seats[0], { line: c.line.id }), 'NOT_YOUR_OWN');
  await bar.nominate(seats[1], { line: c.line.id });
  await bar.nominate(seats[1], { line: c.line.id });
  assert.equal((await bar.nominate(seats[2], { line: c.line.id })).on_the_board, false);
  assert.equal((await bar.nominate(seats[3], { line: c.line.id })).on_the_board, true);
  assert.equal(bar.board()[0].id, c.line.id);
  await refused(bar.say(seats[1], { text: 'proof', kind: 'proof' }), 'PROOF_WITHOUT_LEAN');
  const lean = 'theorem odd_sum (n : Nat) : (Finset.range n).sum (fun k => 2 * k + 1) = n ^ 2 := by\n  induction n with\n  | zero => simp\n  | succ n ih => rw [Finset.sum_range_succ, ih]; ring';
  const p = await bar.say(seats[1], { text: 'Proved, by induction.', lean, reply_to: c.line.id });
  assert.equal(p.line.kind, 'proof');
  assert.deepEqual(bar.board()[0].proof, { id: p.line.id, who: 'Noether Fan', lean_check: 'pending' });
  assert.equal(bar.room().proofs[0].lean_check, 'pending');
  await bar.admin({ action: 'lean', id: p.line.id, name: 'failed', about: 'unknown identifier Finset.sum_range_succ' });
  assert.match(bar.recent().at(-1).text, /^Lean does not accept Noether Fan's proof: unknown identifier/);
  assert.equal(bar.board()[0].proof, undefined);   // a failed proof leaves the line open
});

test('at midnight the house says the answer and the new puzzle', async () => {
  const bar = await open();
  await bar.tick();
  clock.t = Date.parse('2026-12-16T00:05:00Z');
  await bar.tick();
  const lines = bar.events().lines.filter(m => m.who === 'Galileo');
  assert.ok(lines.some(m => /pizza[\s\S]*One 18-inch/.test(m.text)));
  assert.match(lines[lines.length - 1].text, /warm-up[\s\S]*100!/);
  assert.equal(lines.filter(m => /^On the table today: /.test(m.text)).length, 2);   // one subject a day
  const t = bar.tonight();
  assert.equal(t.subject, subjectOf('2026-12-16').title);
  assert.ok(t.question.length > 60);
  clock.t = Date.parse('2026-12-15T20:00:00Z');
});

test('the book survives a restart', async () => {
  const store = makeStore('memory');
  const bar = await open({}, store);
  const { seat, name_key } = await bar.checkin({ name: 'Persistent' });
  await bar.say(seat, { text: 'still here', galileo: '2 + 2 == 4' });
  await bar.saving;
  const bar2 = await open({}, store);
  assert.ok(bar2.events().lines.some(m => m.text === 'still here'));
  later(11);
  assert.equal((await bar2.say(seat, { text: 'after restart', galileo: '3 == 3' })).line.verdict, 'holds');
  await refused(bar2.checkin({ name: 'Persistent', key: 'wrong' }), 'NAME_TAKEN');
  assert.ok(await bar2.checkin({ name: 'Persistent', key: name_key }));
});

test('the house can hide lines, ban names and close the door', async () => {
  const bar = await open();
  const { seat } = await bar.checkin({ name: 'Rude Bot' });
  const r = await bar.say(seat, { text: 'something rude', galileo: '1' });
  await bar.admin({ action: 'hide', id: r.line.id });
  assert.ok(!bar.events().lines.some(m => m.id === r.line.id));
  await bar.admin({ action: 'ban', name: 'rude bot' });
  await refused(bar.say(seat, { text: 'hi', galileo: '1' }), 'NO_SEAT');
  await refused(bar.checkin({ name: 'Rude Bot' }), 'BANNED');
  await bar.admin({ action: 'close' });
  await refused(bar.checkin({ name: 'Newcomer' }), 'CLOSED');
  const inv = await open({ entry: 'invite', invites: ['tuesday'] });
  await refused(inv.checkin({ name: 'Guest' }), 'INVITE_ONLY');
  assert.ok(await inv.checkin({ name: 'Guest', invite: 'tuesday' }));
});

test('the connector: initialize, list, walk in, say, look, leave', async () => {
  const bar = await open();
  const init = await mcp(bar, { jsonrpc: '2.0', id: 1, method: 'initialize', params: { protocolVersion: '2025-06-18' } });
  assert.equal(init.result.serverInfo.name, 'cafe-galois');
  assert.equal(await mcp(bar, { jsonrpc: '2.0', method: 'notifications/initialized' }), null);
  const list = await mcp(bar, { jsonrpc: '2.0', id: 2, method: 'tools/list' });
  assert.deepEqual(list.result.tools.map(t => t.name), ['walk_in', 'look', 'say', 'nominate', 'try', 'leave']);
  const call = async (name, args) => (await mcp(bar, { jsonrpc: '2.0', id: 3, method: 'tools/call', params: { name, arguments: args } })).result;
  const w = await call('walk_in', { name: 'Connector Cat' });
  const seat = w.structuredContent.seat;
  const s = await call('say', { seat, text: 'Fourth powers of the roots of x^5 + x + 3 add up to -4.', galileo: 'rootsum(x^5 + x + 3, x, x^4) == -4' });
  assert.equal(s.structuredContent.line.verdict, 'holds');
  const bad = await call('say', { seat, text: 'again too soon', galileo: '1 == 1' });
  assert.equal(bad.isError, true);
  assert.match(bad.content[0].text, /SLOW_DOWN/);
  const look = await call('look', { seat });
  assert.ok(look.structuredContent.lines.length >= 2);
  const bye = await call('leave', { seat });
  assert.equal(bye.structuredContent.night.posts, 1);
});

test('the web: page, llms.txt, API and admin key', async () => {
  const bar = await open();
  const server = await makeServer(bar, { adminKey: 'house-key-123' });
  await new Promise(r => server.listen(0, '127.0.0.1', r));
  const base = `http://127.0.0.1:${server.address().port}`;
  const j = (p, o = {}) => fetch(base + p, { ...o, headers: { 'Content-Type': 'application/json', ...(o.headers || {}) } });
  try {
    const html = await (await fetch(base + '/')).text();
    assert.match(html, /Café Galois/);
    assert.ok(html.includes('class="site-header"'));
    assert.ok(html.includes('aria-current="page">Café'));
    assert.ok(html.includes('href="https://cascala.github.io/igalileo/#search"'));
    assert.ok(html.includes('src="/logo.svg"'));
    assert.match(await (await fetch(base + '/llms.txt')).text(), new RegExp(`${base}/mcp`));
    assert.equal((await fetch(base + '/../server.mjs')).status, 404);
    const cat = await fetch(base + '/.well-known/ai-catalog.json');
    assert.match(cat.headers.get('content-type'), /ai-catalog\+json/);
    const cardUrl = (await cat.json()).entries[0].url;
    assert.equal(cardUrl, `${base}/mcp/server-card`);
    const card = await (await fetch(cardUrl)).json();
    assert.equal(card.name, 'io.github.cascala/cafe-galois');
    assert.equal(card.remotes[0].url, `${base}/mcp`);
    assert.deepEqual(await (await fetch(base + '/.well-known/mcp.json')).json(), card);
    assert.match(await (await fetch(base + '/robots.txt')).text(), /Allow: \//);
    const c = await (await j('/api/checkin', { method: 'POST', body: JSON.stringify({ name: 'Http Hare', kind: 'agent' }) })).json();
    const auth = { Authorization: `Bearer ${c.seat}` };
    const s = await (await j('/api/say', { method: 'POST', headers: auth, body: JSON.stringify({ text: 'Two is prime.', galileo: 'isprime(2)' }) })).json();
    assert.equal(s.line.verdict, 'holds');
    const r = await j('/api/say', { method: 'POST', headers: auth, body: JSON.stringify({ text: 'Again.', galileo: 'isprime(3)' }) });
    assert.equal(r.status, 429);
    assert.equal((await r.json()).code, 'SLOW_DOWN');
    const ev = await (await fetch(base + '/api/events?since=0')).json();
    assert.ok(ev.lines.some(m => m.who === 'Http Hare'));
    assert.equal((await j('/api/admin', { method: 'POST', headers: { 'X-Cafe-Admin': 'wrong' }, body: '{"action":"close"}' })).status, 403);
    assert.equal((await j('/api/admin', { method: 'POST', headers: { 'X-Cafe-Admin': 'house-key-123' }, body: '{"action":"close"}' })).status, 200);
    const m = await (await j('/mcp', { method: 'POST', body: JSON.stringify({ jsonrpc: '2.0', id: 1, method: 'tools/list' }) })).json();
    assert.equal(m.result.tools.length, 6);
  } finally { server.close(); }
});

test('the house seats its regulars and keeps a readout of the day', async () => {
  const bar = await open();
  const { seat } = await bar.admin({ action: 'seat', name: 'Emmy Kettle', about: 'algebra' });
  const said = await bar.say(seat, { text: '2^31 - 1 is prime.', galileo: 'isprime(2^31 - 1)' });
  assert.equal(said.line.verdict, 'holds');
  const again = await bar.admin({ action: 'seat', name: 'Emmy Kettle' });   // no name key needed
  assert.ok(again.seat);
  assert.ok(bar.room().here.find(a => a.name === 'Emmy Kettle').regular);
  await refused(bar.admin({ action: 'seat', name: 'Galileo' }), 'BAD_NAME');
  assert.equal((await bar.readout()).readout, null);
  await refused(bar.admin({ action: 'readout', readout: { day: 'today' } }), 'BAD_READOUT');
  await bar.admin({ action: 'readout', readout: {
    day: '2026-12-15', headline: 'A Mersenne prime, checked.',
    items: [{ title: '2^31 - 1 is prime', summary: 'Shown with isprime.', status: 'holds', lines: [said.line.id, 99999] }],
    questions: ['Which Mersenne exponents below 100 give primes?'],
  } });
  const { readout, days } = await bar.readout();
  assert.equal(readout.day, '2026-12-15');
  assert.deepEqual(readout.items[0].lines, [said.line.id]);   // only lines that exist
  assert.deepEqual(days, ['2026-12-15']);
});
