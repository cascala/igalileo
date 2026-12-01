// Posts today's (UTC) daily puzzle or classic paper to Bluesky and Threads (and Mastodon if set
// up): the text, the card with its alt text, and the link to the day's page. Reads what the web
// site build published under daily/YYYYMMDD/ or papers/YYYYMMDD/ (post.json and card.png), so
// it posts exactly what the site shows.
//
//   node lite/daily-post.mjs [--series puzzle|paper] [--now] [--date 2026-12-07]
//   node lite/daily-post.mjs --check-logins     sign in to each network, post nothing
//
// Runs every hour the workflow starts it; the puzzle goes out at 9 AM and the paper at 1 PM in
// New York (so daylight saving time needs no change). Without --series the hour picks the
// series; --now posts the given series (the puzzle by default) at once. Nothing is posted unless DAILY_POST=on: otherwise it
// is a dry run that shows the post in the job summary. A network whose secrets are missing
// is skipped. A puzzle already posted (its link is in the account's latest posts) is not
// posted again.
//
//   BLUESKY_HANDLE, BLUESKY_APP_PASSWORD
//   THREADS_TOKEN: a long-lived Threads access token (threads_basic, threads_content_publish).
//     It lasts 60 days; every Monday the run renews it, and with SECRETS_PAT (a token that may
//     write this repository's secrets) it stores the renewed token itself.
//   MASTODON_TOKEN, MASTODON_URL (default https://mathstodon.xyz), optional
import fs from 'node:fs';
import { SITE, SERIES, todayUTC, slug } from './daily.mjs';

const args = process.argv.slice(2);
const now = args.includes('--now');
const nyHour = Number(new Intl.DateTimeFormat('en-US', { timeZone: 'America/New_York', hour: 'numeric', hourCycle: 'h23' }).format(new Date()));
const named = args.includes('--series') ? args[args.indexOf('--series') + 1] : null;
if (named && !SERIES[named]) { console.error(`--series is puzzle or paper, not ${named}`); process.exit(2); }
const S = named ? SERIES[named] : (now ? SERIES.puzzle : Object.values(SERIES).find(s => s.hour === nyHour));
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
    headers: { ...auth, 'Content-Type': 'application/json', 'Idempotency-Key': 'galileo-' + post.url },
    body: JSON.stringify({ status: post.mastodon, media_ids: [media.id], language: 'en', visibility: 'public' })
  })).json();
  return status.url;
}

// ---- Threads ----
const THREADS = 'https://graph.threads.net/v1.0/';
async function threads(post) {
  const token = process.env.THREADS_TOKEN;
  const q = o => new URLSearchParams({ ...o, access_token: token }).toString();
  const mine = await (await get(THREADS + 'me/threads?' + q({ fields: 'text,permalink', limit: '20' }))).json();
  if ((mine.data || []).some(t => (t.text || '').includes(post.url))) return 'already posted';
  // Threads fetches the image itself, from the published card
  const box = await (await get(THREADS + 'me/threads?' + q({ media_type: 'IMAGE', image_url: post.image, text: post.threads || post.bluesky, alt_text: post.alt }), { method: 'POST' })).json();
  for (let k = 0; k < 30; k++) {                           // wait until Threads has the image
    const st = await (await get(THREADS + box.id + '?' + q({ fields: 'status,error_message' }))).json();
    if (st.status === 'FINISHED') break;
    if (st.status === 'ERROR' || st.status === 'EXPIRED') throw new Error('Threads could not take the post: ' + (st.error_message || st.status));
    await new Promise(r => setTimeout(r, 3000));
  }
  const done = await (await get(THREADS + 'me/threads_publish?' + q({ creation_id: box.id }), { method: 'POST' })).json();
  const link = await (await get(THREADS + done.id + '?' + q({ fields: 'permalink' }))).json();
  return link.permalink || 'posted';
}
// a Threads token lasts 60 days: renew it once a week (on Mondays) and store it if allowed to
async function renewThreadsToken() {
  const r = await (await get('https://graph.threads.net/refresh_access_token?' + new URLSearchParams({ grant_type: 'th_refresh_token', access_token: process.env.THREADS_TOKEN }))).json();
  const until = new Date(Date.now() + r.expires_in * 1000).toISOString().slice(0, 10);
  if (r.access_token === process.env.THREADS_TOKEN) return `Threads token renewed, valid until ${until}.`;
  if (!process.env.SECRETS_PAT) return `::warning::Threads gave a new token (valid until ${until}) but SECRETS_PAT is not set, so it was not stored. Store it as THREADS_TOKEN by hand before the old one runs out.`;
  const { execFileSync } = await import('node:child_process');
  execFileSync('gh', ['secret', 'set', 'THREADS_TOKEN', '--repo', process.env.GITHUB_REPOSITORY], { input: r.access_token, env: { ...process.env, GH_TOKEN: process.env.SECRETS_PAT } });
  return `Threads token renewed and stored, valid until ${until}.`;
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
               features: [{ $type: 'app.bsky.richtext.facet#link', uri: post.url }] },
             // hashtags, so the post shows up in tag searches and math feeds
             ...[...text.matchAll(/(^|\s)#(\w+)/g)].map(m => {
               const start = byte(text.slice(0, m.index + m[1].length));
               return { index: { byteStart: start, byteEnd: start + byte('#' + m[2]) },
                        features: [{ $type: 'app.bsky.richtext.facet#tag', tag: m[2] }] };
             })],
    embed: { $type: 'app.bsky.embed.images', images: [{ alt: post.alt, image: blob, aspectRatio: { width: 1200, height: 675 } }] }
  };
  const r = await (await get(xrpc + 'com.atproto.repo.createRecord', {
    method: 'POST', headers: { ...auth, 'Content-Type': 'application/json' },
    body: JSON.stringify({ repo: session.did, collection: 'app.bsky.feed.post', record })
  })).json();
  return `https://bsky.app/profile/${session.handle}/post/${r.uri.split('/').pop()}`;
}

// ---- --check-logins: sign in to each network and say who it is, without posting ----
if (args.includes('--check-logins')) {
  const checks = [
    ['Bluesky', ['BLUESKY_HANDLE', 'BLUESKY_APP_PASSWORD'], async () => {
      const r = await (await get('https://bsky.social/xrpc/com.atproto.server.createSession', {
        method: 'POST', headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ identifier: process.env.BLUESKY_HANDLE, password: process.env.BLUESKY_APP_PASSWORD })
      })).json();
      return 'signed in as @' + r.handle;
    }],
    ['Threads', ['THREADS_TOKEN'], async () => {
      const r = await (await get(THREADS + 'me?' + new URLSearchParams({ fields: 'username', access_token: process.env.THREADS_TOKEN }))).json();
      return 'signed in as @' + r.username;
    }],
    ['Mastodon', ['MASTODON_TOKEN'], async () => {
      const base = (process.env.MASTODON_URL || 'https://mathstodon.xyz').replace(/\/$/, '');
      const r = await (await get(base + '/api/v1/accounts/verify_credentials', { headers: { Authorization: 'Bearer ' + process.env.MASTODON_TOKEN } })).json();
      return 'signed in as @' + r.acct;
    }],
  ];
  let bad = false;
  for (const [name, secrets, check] of checks) {
    if (secrets.some(s => !process.env[s])) { if (name !== 'Mastodon') say(`${name}: not set up (no ${secrets.join(' / ')}).`); continue; }
    try { say(`${name}: ${await check()}`); } catch (e) { bad = true; say(`${name}: sign-in failed: ${e.message}`); }
  }
  say(process.env.SECRETS_PAT ? 'SECRETS_PAT is set: the Threads token renews itself.' : 'SECRETS_PAT is not set: the Threads token must be replaced by hand every 60 days.');
  say(process.env.DAILY_POST === 'on' ? 'DAILY_POST is on: puzzles are posted.' : 'DAILY_POST is not on: daily runs are dry runs.');
  done(bad ? 1 : 0);
}

// ---- the day's post ----
if (!S) { console.log(`It is ${nyHour}:00 in New York, not 9:00 or 13:00: nothing to do in this run.`); process.exit(0); }
const what = S.name.toLowerCase();

// the backlog: ask for more before it runs out
try {
  const bank = JSON.parse(fs.readFileSync(new URL('../daily/' + S.bank, import.meta.url), 'utf8'));
  const ahead = bank.filter(p => p.status === 'approved' && p.date > date).length;
  if (ahead < S.backlog) say(`::warning::Only ${ahead} approved ${S.plural.toLowerCase()} left after ${date}. Time for the next batch.`);
} catch (e) { /* the bank is optional here */ }

let post, png;
try {
  const r = await fetch(`${SITE}${S.dir}/${slug(date)}/post.json`);
  if (r.status === 404) { say(`No ${what} is published for ${date}.`); done(0); }
  if (!r.ok) throw new Error(`post.json: ${r.status}`);
  post = await r.json();
  png = Buffer.from(await (await get(post.image)).arrayBuffer());
} catch (e) { say(`Could not read the ${what} for ${date}: ${e.message}`); done(1); }

say(`### ${S.name}, ${date}${live ? '' : ' (dry run: set the repository variable DAILY_POST to "on" to post)'}`);
say('Bluesky:\n```\n' + post.bluesky + '\n```');
say('Threads:\n```\n' + (post.threads || post.bluesky) + '\n```');
say(`Image: ${post.image} (${png.length} bytes)\n\nAlt text: ${post.alt}`);
if (!live) done(0);

let failed = false;
const networks = [
  ['Bluesky', ['BLUESKY_HANDLE', 'BLUESKY_APP_PASSWORD'], bluesky],
  ['Threads', ['THREADS_TOKEN'], threads],
  ['Mastodon', ['MASTODON_TOKEN'], mastodon],
];
for (const [name, secrets, send] of networks) {
  if (secrets.some(s => !process.env[s])) {
    if (name !== 'Mastodon') say(`${name}: skipped (no ${secrets.join(' / ')}).`);
    continue;
  }
  try { say(`${name}: ${await send(post, png)}`); } catch (e) { failed = true; say(`${name}: failed: ${e.message}`); }
}
if (process.env.THREADS_TOKEN && new Date().getUTCDay() === 1 && S === SERIES.puzzle) {
  try { say(await renewThreadsToken()); } catch (e) { failed = true; say(`Threads token: renewing failed: ${e.message}`); }
}
done(failed ? 1 : 0);
