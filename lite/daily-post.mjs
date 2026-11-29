// Posts today's (UTC) daily puzzle to Mastodon and Bluesky: the text, the card with its alt text,
// and the link to the day's page. Reads what the web site build published under
// daily/YYYYMMDD/ (post.json and card.png), so it posts exactly what the site shows.
//
//   node lite/daily-post.mjs [--now] [--date 2026-12-07]
//
// Runs at 13:00 and 14:00 UTC and goes ahead only at 9 AM in New York (so daylight saving
// time needs no change), unless --now. Nothing is posted unless DAILY_POST=on: otherwise it
// is a dry run that shows the post in the job summary. A network whose secrets are missing
// is skipped. A puzzle already posted (its link is in the account's latest posts) is not
// posted again.
//
//   MASTODON_TOKEN, MASTODON_URL (default https://mathstodon.xyz)
//   BLUESKY_HANDLE, BLUESKY_APP_PASSWORD
import fs from 'node:fs';
import { SITE, todayUTC, slug } from './daily.mjs';

const args = process.argv.slice(2);
const now = args.includes('--now');
const date = args.includes('--date') ? args[args.indexOf('--date') + 1] : todayUTC();
const live = process.env.DAILY_POST === 'on';
const summary = [];
const say = s => { console.log(s); summary.push(s); };
const done = code => {
  if (process.env.GITHUB_STEP_SUMMARY) fs.appendFileSync(process.env.GITHUB_STEP_SUMMARY, summary.join('\n\n') + '\n');
  process.exit(code);
};

async function get(url, opts = {}) {
  const r = await fetch(url, opts);
  if (!r.ok) throw new Error(`${opts.method || 'GET'} ${url.replace(/\?.*/, '')}: ${r.status} ${(await r.text()).slice(0, 300)}`);
  return r;
}

// ---- Mastodon ----
async function mastodon(post, png) {
  const base = (process.env.MASTODON_URL || 'https://mathstodon.xyz').replace(/\/$/, '');
  const auth = { Authorization: 'Bearer ' + process.env.MASTODON_TOKEN };
  const me = await (await get(base + '/api/v1/accounts/verify_credentials', { headers: auth })).json();
  const recent = await (await get(`${base}/api/v1/accounts/${me.id}/statuses?limit=20`, { headers: auth })).json();
  if (recent.some(s => (s.content || '').includes(post.url))) return 'already posted';
  const form = new FormData();
  form.append('file', new Blob([png], { type: 'image/png' }), 'card.png');
  form.append('description', post.alt);
  let media = await (await get(base + '/api/v2/media', { method: 'POST', headers: auth, body: form })).json();
  for (let k = 0; !media.url && k < 30; k++) {             // large images are processed in the background
    await new Promise(r => setTimeout(r, 2000));
    media = await (await get(`${base}/api/v1/media/${media.id}`, { headers: auth })).json();
  }
  const status = await (await get(base + '/api/v1/statuses', {
    method: 'POST',
    headers: { ...auth, 'Content-Type': 'application/json', 'Idempotency-Key': 'galileo-daily-' + post.date },
    body: JSON.stringify({ status: post.mastodon, media_ids: [media.id], language: 'en', visibility: 'public' })
  })).json();
  return status.url;
}

// ---- Bluesky ----
async function bluesky(post, png) {
  const xrpc = 'https://bsky.social/xrpc/';
  const session = await (await get(xrpc + 'com.atproto.server.createSession', {
    method: 'POST', headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ identifier: process.env.BLUESKY_HANDLE, password: process.env.BLUESKY_APP_PASSWORD })
  })).json();
  const auth = { Authorization: 'Bearer ' + session.accessJwt };
  const feed = await (await get(`${xrpc}app.bsky.feed.getAuthorFeed?actor=${encodeURIComponent(session.did)}&limit=20`, { headers: auth })).json();
  if ((feed.feed || []).some(f => (f.post?.record?.text || '').includes(post.url))) return 'already posted';
  const { blob } = await (await get(xrpc + 'com.atproto.repo.uploadBlob', {
    method: 'POST', headers: { ...auth, 'Content-Type': 'image/png' }, body: png
  })).json();
  const text = post.bluesky, at = text.indexOf(post.url);
  const byte = s => Buffer.byteLength(s, 'utf8');
  const record = {
    $type: 'app.bsky.feed.post', text, createdAt: new Date().toISOString(), langs: ['en'],
    facets: [{ index: { byteStart: byte(text.slice(0, at)), byteEnd: byte(text.slice(0, at)) + byte(post.url) },
               features: [{ $type: 'app.bsky.richtext.facet#link', uri: post.url }] }],
    embed: { $type: 'app.bsky.embed.images', images: [{ alt: post.alt, image: blob, aspectRatio: { width: 1200, height: 675 } }] }
  };
  const r = await (await get(xrpc + 'com.atproto.repo.createRecord', {
    method: 'POST', headers: { ...auth, 'Content-Type': 'application/json' },
    body: JSON.stringify({ repo: session.did, collection: 'app.bsky.feed.post', record })
  })).json();
  return `https://bsky.app/profile/${session.handle}/post/${r.uri.split('/').pop()}`;
}

// ---- the day's post ----
const hour = Number(new Intl.DateTimeFormat('en-US', { timeZone: 'America/New_York', hour: 'numeric', hourCycle: 'h23' }).format(new Date()));
if (!now && hour !== 9) { console.log(`It is ${hour}:00 in New York, not 9:00: nothing to do in this run.`); process.exit(0); }

// the backlog: ask for more puzzles before it runs out
try {
  const bank = JSON.parse(fs.readFileSync(new URL('../daily/puzzles.json', import.meta.url), 'utf8'));
  const ahead = bank.filter(p => p.status === 'approved' && p.date > date).length;
  if (ahead < 7) say(`::warning::Only ${ahead} approved daily puzzle${ahead === 1 ? '' : 's'} left after ${date}. Time for the next batch.`);
} catch (e) { /* the bank is optional here */ }

let post, png;
try {
  const r = await fetch(`${SITE}daily/${slug(date)}/post.json`);
  if (r.status === 404) { say(`No daily puzzle is published for ${date}.`); done(0); }
  if (!r.ok) throw new Error(`post.json: ${r.status}`);
  post = await r.json();
  png = Buffer.from(await (await get(post.image)).arrayBuffer());
} catch (e) { say(`Could not read the puzzle for ${date}: ${e.message}`); done(1); }

say(`### Daily puzzle, ${date}${live ? '' : ' (dry run: set the repository variable DAILY_POST to "on" to post)'}`);
say('Bluesky:\n```\n' + post.bluesky + '\n```');
say('Mastodon:\n```\n' + post.mastodon + '\n```');
say(`Image: ${post.image} (${png.length} bytes)\n\nAlt text: ${post.alt}`);
if (!live) done(0);

let failed = false;
const networks = [
  ['Mastodon', ['MASTODON_TOKEN'], mastodon],
  ['Bluesky', ['BLUESKY_HANDLE', 'BLUESKY_APP_PASSWORD'], bluesky],
];
for (const [name, secrets, send] of networks) {
  if (secrets.some(s => !process.env[s])) { say(`${name}: skipped (no ${secrets.join(' / ')}).`); continue; }
  try { say(`${name}: ${await send(post, png)}`); } catch (e) { failed = true; say(`${name}: failed: ${e.message}`); }
}
done(failed ? 1 : 0);
