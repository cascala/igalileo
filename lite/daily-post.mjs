// Posts today's (UTC) daily puzzle or classic paper to Bluesky and Threads (and Mastodon if set
// up): the text, the card with its alt text, and the link to the day's page. Reads what the web
// site build published under daily/YYYYMMDD/ or papers/YYYYMMDD/ (post.json and card.png), so
// it posts exactly what the site shows.
//
//   node lite/daily-post.mjs [--series puzzle|paper] [--now] [--date 2026-12-07]
//   node lite/daily-post.mjs --check-logins     sign in to each network, post nothing
//
// The workflow starts it every hour; the puzzle goes out from 9 AM and the paper from 1 PM in
// New York (so daylight saving time needs no change). A run posts every series whose hour has
// come today in New York and that is not posted yet, so a late or skipped run is made up by
// the next one. --now posts the given series (the puzzle by default) at once. Nothing is
// posted unless DAILY_POST=on: otherwise it is a dry run that shows the post in the job
// summary. A network whose secrets are missing is skipped. A post already out (its link is in
// the account's latest posts) is not posted again.
//
//   BLUESKY_HANDLE, BLUESKY_APP_PASSWORD
//   THREADS_TOKEN: a long-lived Threads access token (threads_basic, threads_content_publish).
//     It lasts 60 days; every Monday the run renews it, and with SECRETS_PAT (a token that may
//     write this repository's secrets) it stores the renewed token itself.
//   MASTODON_TOKEN, MASTODON_URL (default https://mathstodon.xyz), optional
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { SITE, SERIES, todayUTC, slug } from './daily.mjs';
// the banks live in the private repository cascala/galileo-content
const CONTENT = process.env.GALILEO_CONTENT || path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../../galileo-content');

const args = process.argv.slice(2);
const now = args.includes('--now');
const nyHour = Number(new Intl.DateTimeFormat('en-US', { timeZone: 'America/New_York', hour: 'numeric', hourCycle: 'h23' }).format(new Date()));
const named = args.includes('--series') ? args[args.indexOf('--series') + 1] : null;
if (named && !SERIES[named]) { console.error(`--series is puzzle or paper, not ${named}`); process.exit(2); }
// on a schedule: everything due so far today in New York; by hand: the one series asked for
const due = named ? [SERIES[named]] : (now ? [SERIES.puzzle] : Object.values(SERIES).filter(s => s.hour <= nyHour));
const nyDate = new Intl.DateTimeFormat('en-CA', { timeZone: 'America/New_York' }).format(new Date());
const date = args.includes('--date') ? dayArg(args[args.indexOf('--date') + 1]) : (named || now ? todayUTC() : nyDate);
// --date takes 2026-12-07 or 20261207; anything else stops here with a clear message
function dayArg(d) {
  const m = /^(\d{4})-?(\d{2})-?(\d{2})$/.exec((d || '').trim());
  const day = m && `${m[1]}-${m[2]}-${m[3]}`;
  if (!day || isNaN(new Date(day + 'T12:00:00Z'))) { console.error(`--date wants a day like 2026-12-07, got "${d}"`); process.exit(1); }
  return day;
}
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

// The answer follow-up: a reply under the puzzle's own post, the morning after.
async function blueskyReveal(post) {
  const xrpc = 'https://bsky.social/xrpc/';
  const session = await (await get(xrpc + 'com.atproto.server.createSession', {
    method: 'POST', headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ identifier: process.env.BLUESKY_HANDLE, password: process.env.BLUESKY_APP_PASSWORD })
  })).json();
  const auth = { Authorization: 'Bearer ' + session.accessJwt };
  const feed = await (await get(`${xrpc}app.bsky.feed.getAuthorFeed?actor=${encodeURIComponent(session.did)}&limit=30`, { headers: auth })).json();
  const mine = (feed.feed || []).map(f => f.post).filter(q => q?.author?.did === session.did && (q.record?.text || '').includes(post.url));
  if (mine.some(q => q.record.reply)) return 'already posted';
  const parent = mine.find(q => !q.record.reply);
  if (!parent) return 'skipped (the puzzle itself is not among the latest posts)';
  const text = post.reveal, at = text.indexOf(post.url), byte = s => Buffer.byteLength(s, 'utf8');
  const ref = { uri: parent.uri, cid: parent.cid };
  const record = {
    $type: 'app.bsky.feed.post', text, createdAt: new Date().toISOString(), langs: ['en'],
    reply: { root: ref, parent: ref },
    facets: [{ index: { byteStart: byte(text.slice(0, at)), byteEnd: byte(text.slice(0, at)) + byte(post.url) },
               features: [{ $type: 'app.bsky.richtext.facet#link', uri: post.url }] }],
  };
  const r = await (await get(xrpc + 'com.atproto.repo.createRecord', {
    method: 'POST', headers: { ...auth, 'Content-Type': 'application/json' },
    body: JSON.stringify({ repo: session.did, collection: 'app.bsky.feed.post', record })
  })).json();
  return `https://bsky.app/profile/${session.handle}/post/${r.uri.split('/').pop()}`;
}
// yesterday's puzzle gets its answer when today's goes out; true if it failed
async function reveal() {
  const y = new Date(new Date(date + 'T12:00:00Z') - 864e5).toISOString().slice(0, 10);
  let post;
  try {
    const r = await fetch(`${SITE}${SERIES.puzzle.dir}/${slug(y)}/post.json`);
    if (!r.ok) return false;
    post = await r.json();
  } catch (e) { return false; }
  if (!post.reveal) return false;
  say(`### Answer follow-up, ${y}\n` + '```\n' + post.reveal + '\n```');
  if (!live) return false;
  if (!process.env.BLUESKY_HANDLE || !process.env.BLUESKY_APP_PASSWORD) return false;
  try { say(`Bluesky: ${await blueskyReveal(post)}`); return false; } catch (e) { say(`Bluesky: answer follow-up failed: ${e.message}`); return true; }
}

// How the latest posts did: likes, reposts and replies, in the run summary.
async function blueskyStats() {
  if (!process.env.BLUESKY_HANDLE || !process.env.BLUESKY_APP_PASSWORD) return;
  try {
    const xrpc = 'https://bsky.social/xrpc/';
    const session = await (await get(xrpc + 'com.atproto.server.createSession', {
      method: 'POST', headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({ identifier: process.env.BLUESKY_HANDLE, password: process.env.BLUESKY_APP_PASSWORD })
    })).json();
    const feed = await (await get(`${xrpc}app.bsky.feed.getAuthorFeed?actor=${encodeURIComponent(session.did)}&limit=30`, { headers: { Authorization: 'Bearer ' + session.accessJwt } })).json();
    const rows = (feed.feed || []).map(f => f.post).filter(q => q?.author?.did === session.did && !q.record?.reply)
      .map(q => `| ${q.record.createdAt.slice(0, 10)} | ${q.likeCount || 0} | ${q.repostCount || 0} | ${q.replyCount || 0} | ${(q.record.text || '').split('\n')[0].slice(0, 60).replace(/\|/g, '/')} |`);
    if (rows.length) say('### Bluesky so far\n| Day | Likes | Reposts | Replies | Post |\n|---|---|---|---|---|\n' + rows.join('\n'));
  } catch (e) { say(`Bluesky counts could not be read: ${e.message}`); }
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

// ---- the day's posts ----
if (!due.length) { console.log(`It is ${nyHour}:00 in New York, before 9:00: nothing to do in this run.`); process.exit(0); }

// one series: true if anything failed
async function send(S) {
  const what = S.name.toLowerCase();
  if (S.hold) { say(`${S.plural} are on hold: nothing is posted.`); return false; }
  // the backlog: ask for more before it runs out
  try {
    const bank = JSON.parse(fs.readFileSync(path.join(CONTENT, 'daily', S.bank), 'utf8'));
    const ahead = bank.filter(p => p.status === 'approved' && p.date > date).length;
    if (ahead < S.backlog) say(`::warning::Only ${ahead} approved ${S.plural.toLowerCase()} left after ${date}. Time for the next batch.`);
  } catch (e) { /* the bank is optional here */ }

  let post, png;
  try {
    const r = await fetch(`${SITE}${S.dir}/${slug(date)}/post.json`);
    if (r.status === 404) { say(`No ${what} is published for ${date}.`); return false; }
    if (!r.ok) throw new Error(`post.json: ${r.status}`);
    post = await r.json();
    png = Buffer.from(await (await get(post.image)).arrayBuffer());
  } catch (e) { say(`Could not read the ${what} for ${date}: ${e.message}`); return true; }

  say(`### ${S.name}, ${date}${live ? '' : ' (dry run: set the repository variable DAILY_POST to "on" to post)'}`);
  say('Bluesky:\n```\n' + post.bluesky + '\n```');
  say('Threads:\n```\n' + (post.threads || post.bluesky) + '\n```');
  say(`Image: ${post.image} (${png.length} bytes)\n\nAlt text: ${post.alt}`);
  if (!live) return false;

  let failed = false, fresh = false;
  const networks = [
    ['Bluesky', ['BLUESKY_HANDLE', 'BLUESKY_APP_PASSWORD'], bluesky],
    ['Threads', ['THREADS_TOKEN'], threads],
    ['Mastodon', ['MASTODON_TOKEN'], mastodon],
  ];
  for (const [name, secrets, go] of networks) {
    if (secrets.some(s => !process.env[s])) {
      if (name !== 'Mastodon') say(`${name}: skipped (no ${secrets.join(' / ')}).`);
      continue;
    }
    try {
      const out = await go(post, png);
      if (out !== 'already posted') fresh = true;
      say(`${name}: ${out}`);
    } catch (e) { failed = true; say(`${name}: failed: ${e.message}`); }
  }
  // once a week, with the Monday puzzle (not on the later runs that find it already posted)
  if (fresh && process.env.THREADS_TOKEN && new Date().getUTCDay() === 1 && S === SERIES.puzzle) {
    try { say(await renewThreadsToken()); } catch (e) { failed = true; say(`Threads token: renewing failed: ${e.message}`); }
  }
  return failed;
}

let failed = false;
for (const S of due) {
  // yesterday's answer first, so that today's puzzle stays on top of the profile
  if (S === SERIES.puzzle) failed = (await reveal()) || failed;
  failed = (await send(S)) || failed;
}
if (due.includes(SERIES.puzzle)) await blueskyStats();
done(failed ? 1 : 0);
