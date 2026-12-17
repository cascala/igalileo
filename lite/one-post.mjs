// One-off Bluesky post from a folder holding post.json ({ text, url, alt }) and card.png:
//   node lite/one-post.mjs social/<name>            dry run: prints what it would post
//   node lite/one-post.mjs social/<name> --post     posts it, once
// It never posts twice: if a recent post of the account already has the same text, it stops.
// Bluesky only. Secrets: BLUESKY_HANDLE, BLUESKY_APP_PASSWORD.
import fs from 'node:fs';
import path from 'node:path';

const [dir, flag] = process.argv.slice(2);
if (!dir) { console.error('usage: node lite/one-post.mjs <folder> [--post]'); process.exit(2); }
const post = JSON.parse(fs.readFileSync(path.join(dir, 'post.json'), 'utf8'));
const png = fs.readFileSync(path.join(dir, 'card.png'));
const summary = [];
const say = s => { console.log(s); summary.push(s); };
const done = code => {
  if (process.env.GITHUB_STEP_SUMMARY) fs.appendFileSync(process.env.GITHUB_STEP_SUMMARY, summary.join('\n\n') + '\n');
  process.exit(code);
};
const graphemes = [...new Intl.Segmenter().segment(post.text)].length;
if (graphemes > 300) { say(`Text is ${graphemes} characters, Bluesky allows 300.`); done(1); }
if (!post.text.includes(post.url)) { say('The text must contain the url.'); done(1); }
if (png.length > 976000) { say(`card.png is ${png.length} bytes, Bluesky allows 976 KB.`); done(1); }
say('```\n' + post.text + '\n```\n\nAlt text: ' + post.alt);
if (flag !== '--post') { say('Dry run: nothing posted.'); done(0); }

async function get(url, opts = {}) {
  const r = await fetch(url, opts);
  if (!r.ok) throw new Error(`${opts.method || 'GET'} ${url.replace(/\?.*/, '')}: ${r.status} ${(await r.text()).slice(0, 300)}`);
  return r;
}
const xrpc = 'https://bsky.social/xrpc/';
const session = await (await get(xrpc + 'com.atproto.server.createSession', {
  method: 'POST', headers: { 'Content-Type': 'application/json' },
  body: JSON.stringify({ identifier: process.env.BLUESKY_HANDLE, password: process.env.BLUESKY_APP_PASSWORD })
})).json();
const auth = { Authorization: 'Bearer ' + session.accessJwt };
const feed = await (await get(`${xrpc}app.bsky.feed.getAuthorFeed?actor=${encodeURIComponent(session.did)}&limit=100`, { headers: auth })).json();
const old = (feed.feed || []).find(f => f.post?.record?.text === post.text);
if (old) { say(`Already posted: https://bsky.app/profile/${session.handle}/post/${old.post.uri.split('/').pop()}`); done(0); }
const { blob } = await (await get(xrpc + 'com.atproto.repo.uploadBlob', {
  method: 'POST', headers: { ...auth, 'Content-Type': 'image/png' }, body: png
})).json();
const byte = s => Buffer.byteLength(s, 'utf8');
const at = byte(post.text.slice(0, post.text.indexOf(post.url)));
const w = png.readUInt32BE(16), h = png.readUInt32BE(20);
const record = {
  $type: 'app.bsky.feed.post', text: post.text, createdAt: new Date().toISOString(), langs: [post.lang || 'en'],
  facets: [{ index: { byteStart: at, byteEnd: at + byte(post.url) }, features: [{ $type: 'app.bsky.richtext.facet#link', uri: post.url }] }],
  embed: { $type: 'app.bsky.embed.images', images: [{ alt: post.alt, image: blob, aspectRatio: { width: w, height: h } }] }
};
const r = await (await get(xrpc + 'com.atproto.repo.createRecord', {
  method: 'POST', headers: { ...auth, 'Content-Type': 'application/json' },
  body: JSON.stringify({ repo: session.did, collection: 'app.bsky.feed.post', record })
})).json();
say(`Posted: https://bsky.app/profile/${session.handle}/post/${r.uri.split('/').pop()}`);
done(0);
