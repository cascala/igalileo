import { navigation, navigationAssets } from './navigation.mjs';
// The daily series: the puzzle (daily/puzzles.json) and the classic paper (daily/papers.json).
// Checks every entry in a bank with the WebAssembly engine, draws its picture, and builds the
// pages and the social media post of each published day.
//
//   node lite/daily.mjs galileo.wasm daily/puzzles.json --check          answers only, no files
//   node lite/daily.mjs galileo.wasm daily/puzzles.json --site _site/daily [--today 2026-12-07]
//   node lite/daily.mjs galileo.wasm daily/puzzles.json --preview out/    every puzzle, for review
//   node lite/daily.mjs galileo.wasm daily/papers.json --site _site/papers
//
// An entry is published once its status is "approved" and its date has begun in UTC, at
// daily/YYYYMMDD/ or papers/YYYYMMDD/ (the site build runs just after midnight UTC).
// --site writes, for each published day, daily/<date>/index.html, card.png and post.json, and
// the archive daily/index.html; once both series are written, puzzles-and-papers/index.html shows
// the latest of each (a section of its own, apart from the lessons). Cards are drawn by a headless Chromium (playwright or
// playwright-core; CHROME=/path/to/chrome picks the browser).
import fs from 'node:fs';
import path from 'node:path';
import zlib from 'node:zlib';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { frame } from './frame.mjs';
import { checkSteps, loadAllowed, judge, report } from './clean-code.mjs';

// loaded in main(): it needs the packages in lite/kernel, which daily-post.mjs runs without
let markdown, parts, cell;

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
export const SITE = (process.env.GALILEO_SITE || 'https://cascala.github.io/igalileo/').replace(/\/?$/, '/');
const PLAYGROUND = SITE + 'playground/';
const BLUESKY_LIMIT = 300;
// Optional fields of an entry that shape its post: hook (an opening line), and for a puzzle
// choices (2 to 6 answers to pick from) and reveal (the answer in a sentence, posted the next
// morning as a reply under the puzzle).
// The two series. A bank named papers.json is the classic paper; any other bank is the puzzle.
export const SERIES = {
  puzzle: {
    dir: 'daily', name: 'Daily puzzle', plural: 'Daily puzzles', hour: 9, backlog: 7, bank: 'puzzles.json',
    topics: ['Algebra', 'Number theory', 'Geometry', 'Calculus', 'Probability', 'Pictures', 'Physics', 'History', 'Analysis'],
    fields: ['id', 'topic', 'question', 'alt', 'picture', 'answer'],
    tags: { bluesky: ['#MathSky', '#math', '#puzzle'], threads: ['#math'], mastodon: ['#math', '#puzzle'] },
  },
  paper: {
    dir: 'papers', name: 'Classic paper', plural: 'Classic papers', hour: 13, backlog: 3, bank: 'papers.json',
    topics: ['Relativity', 'Quantum gravity', 'Electromagnetics', 'Mechanics', 'Quantum', 'Mathematics'],
    fields: ['id', 'topic', 'title', 'authors', 'year', 'journal', 'source', 'question', 'headline', 'summary', 'about', 'alt', 'picture', 'answer'],
    tags: { bluesky: ['#PhysicsSky', '#physics', '#relativity'], threads: ['#physics'], mastodon: ['#physics', '#relativity'] },
  },
};
let S = SERIES.puzzle;
export const setSeries = s => { S = s; };
export const seriesOf = bankPath => path.basename(bankPath) === 'papers.json' ? SERIES.paper : SERIES.puzzle;
// a paper may carry its own label in place of the series' name, such as "New paper"
const label = p => p.label || S.name;
// An entry's own tags are its Bluesky tags; the other networks take the same ones without the
// feed tags (#MathSky), Threads only the first.
const tagsOf = (p, network) => {
  if (!p.tags) return S.tags[network] || [];
  if (network === 'bluesky') return p.tags;
  const plain = p.tags.filter(t => !/Sky$/.test(t));
  return network === 'threads' ? plain.slice(0, 1) : plain;
};

// ---- the engine ----
function engine(wasmPath) {
  const mod = new WebAssembly.Module(fs.readFileSync(wasmPath));
  const e = new WebAssembly.Instance(mod, {}).exports, enc = new TextEncoder(), dec = new TextDecoder();
  const put = s => { const b = enc.encode(s), p = e.galileo_alloc(b.length); new Uint8Array(e.memory.buffer, p, b.length).set(b); return [p, b.length]; };
  const reply = n => dec.decode(new Uint8Array(e.memory.buffer, e.galileo_reply_ptr(), n));
  return {
    run: code => JSON.parse(reply(e.galileo_execute(...put(code)))),
    png: svg => Buffer.from(reply(e.galileo_export(...put(svg), 0)), 'base64'),
    reset: () => e.galileo_reset(),
  };
}
const shown = r => {                               // the value an entry shows (not its notes)
  const o = (r.outputs || []).find(o => !o.notes && (o.text != null || o.data));
  return o ? (o.text != null ? o.text : o.data['text/plain']) : undefined;
};

// ---- share links, the same format as site/share.js ----
const b64url = b => Buffer.from(b).toString('base64').replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
export function shareLink(entries) {
  const raw = Buffer.from(JSON.stringify(entries.map(String)));
  let kind = 'u', data = b64url(raw);
  const packed = b64url(zlib.deflateRawSync(raw, { level: 9 }));
  if (packed.length < data.length) { kind = 'z'; data = packed; }
  return PLAYGROUND + '#s=' + kind + data.length.toString(36) + '.' + data;
}

// ---- dates: a new puzzle at midnight UTC ----
export const todayUTC = () => new Date().toISOString().slice(0, 10);
export const slug = date => date.replace(/-/g, '');            // 2026-12-07 -> 20261207
const longDate = d => new Date(d + 'T12:00:00Z').toLocaleDateString('en-US', { weekday: 'long', year: 'numeric', month: 'long', day: 'numeric', timeZone: 'UTC' });

// ---- the post ----
export const pageUrl = p => SITE + S.dir + '/' + slug(p.date) + '/';
// The tags each network gets; Bluesky drops the last ones when a long question needs the room
// (Threads takes one topic tag per post). A paper may name its own Bluesky tags.
export function postText(p, network) {
  // The hook comes first (the question itself, or a paper's human angle); the series label
  // goes last, with the tags. A puzzle may offer choices, so that a one-letter reply is a guess.
  const hook = p.hook ? `${p.hook}\n\n` : '';
  const base = S === SERIES.paper
    ? `${hook}${p.summary}\n\nRedo it in Galileo: ${pageUrl(p)}\n\n${label(p)} · ${p.authors}, ${p.year}`
    : `${hook}${p.question}\n\n${p.choices ? choiceLine(p) + '\n\n' : ''}Reply with your guess! ${p.reveal ? 'Answer tomorrow, or peek' : 'Worked answer'}: ${pageUrl(p)}\n\nDaily puzzle`;
  const tags = tagsOf(p, network);
  for (let n = tags.length; n > 0; n--) {
    const text = `${base} ${tags.slice(0, n).join(' ')}`;
    if (network !== 'bluesky' || graphemes(text) <= BLUESKY_LIMIT || n === 1) return text;
  }
  return base;
}
const choiceLine = p => p.choices.map((c, k) => `${'ABCDEF'[k]}) ${c}`).join('   ');
// The next morning's follow-up, a reply under the puzzle's own post: the answer in a sentence.
export const revealText = p => p.reveal ? `Yesterday's answer: ${p.reveal}\n\nEvery step, ready to run: ${pageUrl(p)}` : '';
const graphemes = s => [...new Intl.Segmenter('en', { granularity: 'grapheme' }).segment(s)].length;

// ---- a puzzle's answer: a live document, answers/<id>.md next to the bank ----
function answerText(p) {
  const file = path.join(BANK_DIR, 'answers', p.id + '.md');
  return fs.existsSync(file) ? fs.readFileSync(file, 'utf8') : '';
}

// ---- checking ----
const errText = e => typeof e === 'string' ? e : (e && (e.evalue || e.message || e.text)) || JSON.stringify(e);
// A paper's session, which its link replays: the question word for word, then the calculation.
// A puzzle's: the blocks of its answer.
export const session = p => S === SERIES.puzzle ? p.answer : [
  `// ${label(p)} · ${p.authors}, ${p.year}: ${p.title}\n` + p.question.split('\n').map(l => `// ${l}`).join('\n'),
  ...p.answer,
];
// clippings and pages of the original paper, next to the bank: scans/<id>/
let BANK_DIR = '.', ALLOWED = {};
const scanDir = p => path.join(BANK_DIR, 'scans', p.id);
// a step's flow item as code: an answer entry, or {draw: entry} (a picture, its code folded away)
const codeOf = it => typeof it === 'string' ? it : it && it.draw;
// the names an entry defines: x = ..., [a, b] = ..., f(x) := ... (several on one line, split by ;)
const definedBy = code => code.split(/[;\n]/).flatMap(part => {
  const m = /^\s*(\w+)\s*(\([^)]*\))?\s*:?=(?!=)/.exec(part);
  if (m) return [m[1]];
  const u = /^\s*\[([\w\s,]+)\]\s*=(?!=)/.exec(part);
  return u ? u[1].split(',').map(n => n.trim()) : [];
});
function check(g, p) {
  const errs = [], replies = {};
  if (S === SERIES.puzzle) {
    const text = answerText(p);
    p.doc = parts(text);
    p.answer = p.doc.filter(x => x.code).map(x => x.code);
    if (p.doc.length && !p.doc.some(x => /\*\*Answer:\*\*/.test(x.text || ''))) errs.push('the answer has no "**Answer:**"');
  }
  for (const k of S.fields) if (!p[k] || (Array.isArray(p[k]) && !p[k].length)) errs.push(`missing "${k}"`);
  if (p.tags && (!Array.isArray(p.tags) || p.tags.some(t => !/^#\w+$/.test(t)))) errs.push(`tags must be hashtags such as "#math"`);
  if (p.date && !/^\d{4}-\d{2}-\d{2}$/.test(p.date)) errs.push(`date "${p.date}" is not YYYY-MM-DD`);
  if (!['draft', 'approved'].includes(p.status)) errs.push(`status is "${p.status}", not "draft" or "approved"`);
  if (p.topic && !S.topics.includes(p.topic)) errs.push(`topic "${p.topic}" is not one of ${S.topics.join(', ')}`);
  if (p.date && p.question && graphemes(postText(p, 'bluesky')) > BLUESKY_LIMIT) errs.push(`the post is longer than ${BLUESKY_LIMIT} characters`);
  if (p.date && p.reveal && graphemes(revealText(p)) > BLUESKY_LIMIT) errs.push(`the answer follow-up is longer than ${BLUESKY_LIMIT} characters`);
  if (p.choices && !(Array.isArray(p.choices) && p.choices.length >= 2 && p.choices.length <= 6)) errs.push('choices is a list of 2 to 6 answers');
  if (errs.length) return { errs };
  // the picture: the last entry must show a plot
  g.reset();
  let svg;
  const drawn = [];
  for (const code of p.picture) {
    const r = g.run(code);
    if (r.error) { errs.push(`picture: ${code}: ${errText(r.error)}`); break; }
    drawn.push({ code, out: shown(r), where: `picture: ${code.split('\n')[0]}` });
    for (const o of r.outputs || []) if (o.data && o.data['image/svg+xml']) svg = o.data['image/svg+xml'];
  }
  if (!svg && !errs.length) errs.push('picture: no plot');
  const png = svg ? g.png(svg) : null;
  if (svg && !png.length) errs.push('picture: the plot could not be turned into a PNG');
  // the answer: every entry runs, and the expected values come out
  g.reset();
  const got = {}, outs = {}, wavs = {};
  if (S === SERIES.puzzle) g.run('explain = "off"'); // the answer's text does the explaining
  for (const code of session(p)) {
    const r = g.run(code);
    if (r.error) { errs.push(`answer: ${code}: ${errText(r.error)}`); break; }
    got[code] = shown(r);
    replies[code] = r;
    // expect names an entry; a block may set things up on the lines above it
    for (let at = code.indexOf('\n'); at >= 0; at = code.indexOf('\n', at + 1)) got[code.slice(at + 1)] = shown({ outputs: [...(r.outputs || [])].reverse() });
    const heard = (r.outputs || []).find(o => o.data && o.data['audio/wav']);
    if (heard) wavs[code] = heard.data['audio/wav'];
    const o = (r.outputs || []).find(o => !o.notes && o.data && o.data['text/latex']);
    const pic = (r.outputs || []).find(o => o.data && o.data['image/svg+xml']);
    outs[code] = { text: got[code], tex: o ? o.data['text/latex'].replace(/^\$\$|\$\$$/g, '') : null, svg: pic ? pic.data['image/svg+xml'] : null };
  }
  // the sound to play on the page is one of the answer's entries
  const wav = p.sound && wavs[p.sound] ? Buffer.from(wavs[p.sound], 'base64') : null;
  if (p.sound && !wav && !errs.length) errs.push(`sound: "${p.sound}" is not an entry of the answer that makes a sound`);
  // the paper beside the calculation: each row quotes the paper and names entries of the answer
  // no magic variables: a name the answer defines may be used on the page only after a block
  // above it (or the entry itself) has defined it there
  const named = new Set((p.answer || []).flatMap(definedBy)), onPage = new Set();
  const pageBlocks = (what, k, codes) => {
    for (const code of codes.filter(c => typeof c === 'string')) {
      if (!(code in outs)) { errs.push(`${what} ${k + 1}: "${code}" is not one of the answer's entries`); continue; }
      const defs = definedBy(code);
      const body = defs.length && !/^\w+\s*\(/.test(code) ? code.slice(code.indexOf('=') + 1) : code.replace(/^\w+\s*\(([^)]*)\)\s*:=/, '');
      const args = (/^\w+\s*\(([^)]*)\)\s*:=/.exec(code) || ['', ''])[1].split(',').map(a => a.trim());
      for (const w of new Set(body.replace(/"[^"]*"/g, '').match(/[A-Za-z_]\w*/g) || [])) if (named.has(w) && !onPage.has(w) && !args.includes(w) && !defs.includes(w)) errs.push(`${what} ${k + 1}: "${code}" uses ${w} before a block on the page defines it`);
      defs.forEach(d => onPage.add(d));
    }
  };
  for (const [k, row] of (p.beside || []).entries()) {
    if (!row.where || !(row.says || row.tex)) errs.push(`beside ${k + 1}: needs "where" and "says" or "tex"`);
    pageBlocks('beside', k, row.code || []);
    if (row.scan && !fs.existsSync(path.join(scanDir(p), row.scan))) errs.push(`beside ${k + 1}: no scan ${row.scan} in scans/${p.id}/`);
    for (const f of row.hand ? [row.hand.scan, row.hand.page] : []) if (!fs.existsSync(path.join(scanDir(p), f || ''))) errs.push(`beside ${k + 1}: no scan ${f} in scans/${p.id}/`);
  }
  // the calculation step by step: prose between the answer's entries, each entry shown once,
  // every entry of the answer on the page (its comments are the playground's short notes)
  for (const [k, step] of (p.steps || []).entries()) {
    if (!step.title || !(step.flow || []).length) errs.push(`step ${k + 1}: needs "title" and "flow"`);
    for (const it of step.flow || []) if (typeof it !== 'string' && !it.say && !it.tex && !it.draw) errs.push(`step ${k + 1}: a flow item is an answer entry, {say}, {tex} or {draw}`);
    pageBlocks('step', k, (step.flow || []).map(codeOf));
  }
  if (p.steps) {
    const shownOnPage = p.steps.flatMap(s => (s.flow || []).map(codeOf).filter(c => typeof c === 'string'));
    for (const code of p.answer) if (!/^\s*\/\//.test(code) && !shownOnPage.includes(code)) errs.push(`steps: the answer's "${code.split('\n')[0]}" is not on the page`);
    for (const code of new Set(shownOnPage)) if (shownOnPage.indexOf(code) !== shownOnPage.lastIndexOf(code)) errs.push(`steps: "${code}" is shown twice`);
  }
  // clean code (lite/clean-code.mjs): no result retyped, no number typed three times unnamed
  const cleanKey = `${path.basename(BANK_DIR)}/${S.bank}#${p.id}`;
  const answer = session(p).filter(c => c in got).map(code => ({ code, out: got[code], where: `answer: ${code.split('\n')[0]}` }));
  errs.push(...report(cleanKey, judge(cleanKey, [...checkSteps(drawn), ...checkSteps(answer)], ALLOWED)).map(e => e.slice(cleanKey.length + 2)));
  for (const [code, want] of p.expect || []) {
    if (!(code in got)) errs.push(`expect: "${code}" is not one of the answer's entries`);
    else if (got[code] !== want) errs.push(`expect: ${code} gives ${got[code]}, not ${want}`);
  }
  g.reset();
  return { errs, png, outs, wav, replies };
}

// ---- pages ----
const esc = s => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
// Page text with its powers raised: 10^7, 7^2026, e^π, e^(−x²) (whose brackets go). Code such as 2.^([0 2]/12)
// stays as typed. Posts, page descriptions and alt text are plain text and keep the ^.
export const raised = s => esc(s).replace(/(?<=[\p{L}\p{N})])\^(?:\(([^()]*)\)|([−-]?[\p{L}\p{N}]+))/gu, (_, a, b) => `<sup>${a ?? b}</sup>`);
const STYLE = `
:root{--bg:#eef1f7;--panel:#fff;--ink:#121a30;--dim:#56617a;--line:#d6dce9;--brass:#a95f00;--brass-ink:#fff;color-scheme:light dark}
@media (prefers-color-scheme:dark){:root{--bg:#0a1022;--panel:#111a31;--ink:#e8ebf4;--dim:#98a2bb;--line:#232f4e;--brass:#f4ab3c;--brass-ink:#1a1205}}
@font-face{font-family:Newsreader;src:url(FONTS/newsreader-latin-wght-normal.woff2) format("woff2");font-weight:200 800;font-display:swap}
@font-face{font-family:"IBM Plex Sans";src:url(FONTS/ibm-plex-sans-latin-400-normal.woff2) format("woff2");font-weight:400;font-display:swap}
@font-face{font-family:"IBM Plex Sans";src:url(FONTS/ibm-plex-sans-latin-600-normal.woff2) format("woff2");font-weight:600;font-display:swap}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--ink);font:17px/1.55 "IBM Plex Sans",system-ui,sans-serif}
main{max-width:860px;margin:0 auto;padding:20px 16px 64px}
main nav{display:flex;flex-wrap:wrap;gap:12px;font-size:15px;margin-bottom:24px}
a{color:var(--brass)}main nav a{color:var(--ink);text-decoration:none}
.kick{color:var(--brass);font-size:13px;font-weight:600;letter-spacing:.12em;text-transform:uppercase}
h1{font:500 clamp(26px,5vw,38px)/1.18 Newsreader,Georgia,serif;margin:8px 0 18px}
.card+audio{display:block;width:100%;margin:16px 0}
.card{display:block;width:100%;height:auto;border-radius:12px;border:1px solid var(--line)}
.hint{color:var(--dim)}
.go{display:inline-block;margin:10px 12px 10px 0;padding:11px 18px;border-radius:999px;background:var(--brass);color:var(--brass-ink);font-weight:600;text-decoration:none}
.go.quiet{background:transparent;color:var(--ink);border:1px solid var(--line)}
ol{list-style:none;padding:0;display:grid;gap:14px;grid-template-columns:repeat(auto-fill,minmax(240px,1fr))}
ol a{display:block;background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:10px;color:var(--ink);text-decoration:none}
ol img{width:100%;height:auto;border-radius:8px;display:block}ol small{color:var(--dim)}ol span{display:block;margin-top:6px;font-size:15px}
.wide{max-width:1120px}.wide>:not(.rows){max-width:828px}
h2{font:500 26px/1.2 Newsreader,Georgia,serif;margin:44px 0 6px}
.rows{display:grid;gap:14px;margin:18px 0}
.row{display:grid;grid-template-columns:minmax(0,1fr) minmax(0,1fr);background:var(--panel);border:1px solid var(--line);border-radius:12px;overflow:hidden}
.row>div{padding:14px 16px;min-width:0}.row>.ours{border-left:1px solid var(--line)}
.row>.match{grid-column:1/-1;border-top:1px solid var(--line);color:var(--dim);font-size:15.5px}
.row>.step{grid-column:1/-1;border-bottom:1px solid var(--line);padding:10px 16px;font:500 19px/1.3 Newsreader,Georgia,serif}
.row>.step b{font:600 11.5px "IBM Plex Sans",system-ui,sans-serif;letter-spacing:.12em;text-transform:uppercase;color:var(--brass);margin-right:10px}
.scan{margin:8px 0 12px}.scan a{display:block;background:#f1ecdf;border:1px solid var(--line);border-radius:6px;overflow:hidden}
.scan img{display:block;width:100%;height:auto;filter:brightness(1.22) contrast(1.3);mix-blend-mode:multiply}
.scan figcaption{font-size:13px;color:var(--dim);margin-top:5px}
.pages{display:flex;gap:10px;overflow-x:auto;padding:4px 0 10px;margin:14px 0 4px}
.pages a{flex:none;width:92px;color:var(--dim);font-size:12.5px;text-align:center;text-decoration:none}
.pages img{display:block;width:100%;height:auto;border:1px solid var(--line);border-radius:4px;margin-bottom:3px;background:#f1ecdf}
.english{font-size:11.5px;font-weight:600;letter-spacing:.12em;text-transform:uppercase;color:var(--dim);margin-top:10px}
.ours p{font-size:16px;margin:10px 0 4px}.ours p code,.match code{font-size:.92em;background:var(--bg);padding:1px 5px;border-radius:4px}
.row .kick{font-size:11.5px}.row .where{font-weight:600;margin:2px 0 6px}.row p{margin:6px 0}
.row q{font-family:Newsreader,Georgia,serif;font-size:18px}
.tex.plain{text-align:center;font-family:ui-monospace,Menlo,monospace}
.tex{overflow-x:auto;overflow-y:hidden;padding:6px 0;font-size:15.5px}
.rows .galileo-cell{margin:8px 0 2px}.galileo-cell:has(.gg-out:not(:empty))+.tex{display:none}
.walk{display:grid;gap:18px;margin:18px 0}
.wstep{background:var(--panel);border:1px solid var(--line);border-radius:12px;overflow:hidden}
.wstep>.step{border-bottom:1px solid var(--line);padding:10px 18px;font:500 20px/1.3 Newsreader,Georgia,serif}
.wstep>.step b{font:600 11.5px "IBM Plex Sans",system-ui,sans-serif;letter-spacing:.12em;text-transform:uppercase;color:var(--brass);margin-right:10px}
.wbody{padding:6px 18px 14px}.wbody>p{margin:12px 0}.wbody p code{font-size:.92em;background:var(--bg);padding:1px 5px;border-radius:4px}
.walk .galileo-cell{margin:10px 0 2px}.galileo-cell:has(.gg-out:not(:empty))+.static{display:none}
.static.plot svg,.draw svg{display:block;max-width:100%;height:auto;margin:6px auto}
.draw{margin:12px 0 4px}.drawcode{margin:0 0 12px;font-size:14.5px;color:var(--dim)}.drawcode summary{cursor:pointer;width:max-content}
.drawcode[open] summary{margin-bottom:6px}
.row pre{margin:8px 0 2px;padding:9px 11px;border-radius:8px;background:var(--bg);font:13.5px/1.5 ui-monospace,SFMono-Regular,Menlo,monospace;white-space:pre-wrap;overflow-wrap:anywhere}
@media (max-width:760px){.row{grid-template-columns:minmax(0,1fr)}.row>.ours{border-left:0;border-top:1px solid var(--line)}}
footer{margin-top:40px;color:var(--dim);font-size:14px}`;
const head = (title, desc, fonts, extra = '') => `<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>${esc(title)}</title><meta name="description" content="${esc(desc)}">${extra}
<link rel="icon" href="${fonts.replace('fonts', 'logo.svg')}" type="image/svg+xml">
<style>${STYLE.replace(/FONTS/g, fonts)}</style>${navigationAssets(fonts.replace(/fonts$/, ''))}</head>`;
const nav = up => `<nav aria-label="Puzzles and papers"><span><a href="${up}${HUB}/">Puzzles and papers</a> · <a href="${up}daily/">Daily puzzles</a> · <a href="${up}papers/">Classic papers</a></span></nav>`;
const follow = '<a href="https://bsky.app/profile/mathgalileo.bsky.social">Follow @mathgalileo on Bluesky</a>';
const star = text => `<a href="https://github.com/cascala/galileo">${text}</a>`;

// ---- classic paper pages ----
const cite = p => `${esc(p.authors)}, “${esc(p.title)}”, ${p.journal} (${esc(p.year)})`;
// The paper beside the calculation: one row per step, the paper's own equations on the left
// (typeset here from the paper) and the Galileo entries with their results on the right.
const tex = (t, plain) => `<div class="tex" data-tex="${esc(t)}">${esc(plain == null ? t : plain)}</div>`;
function beside(p) {
  if (!p.beside) return '';
  const scans = p.scans;                       // {pages: [189, ...], credit}: the whole original, page by page
  const rows = p.beside.map((row, k) => `<div class="row" id="step-${k + 1}">
${row.title ? `<div class="step"><b>Step ${k + 1} of ${p.beside.length}</b>${row.title}</div>` : ''}
<div class="paper"><div class="kick">In the paper</div><div class="where">${esc(row.where)}</div>
${row.scan ? `<figure class="scan"><a href="scan/${row.page ? `page-${row.page}.jpg` : esc(row.scan)}"><img src="scan/${esc(row.scan)}" alt="${esc(`The passage as printed${row.page ? ` on page ${row.page}` : ''}: ${row.where}`)}" loading="lazy"></a><figcaption>As printed${row.page ? ` on page ${row.page}` : ''}. Select it to see the whole page.</figcaption></figure>${row.hand ? `<figure class="scan"><a href="scan/${esc(row.hand.page)}"><img src="scan/${esc(row.hand.scan)}" alt="${esc(row.hand.alt)}" loading="lazy"></a><figcaption>${row.hand.caption} Select it to see the whole page.</figcaption></figure>` : ''}<div class="english">In English</div>` : ''}
${row.says ? `<p>${row.says}</p>` : ''}${(row.tex || []).map(t => tex(t)).join('')}</div>
<div class="ours"><div class="kick">In Galileo</div>
${(row.code || []).map(code => typeof code !== 'string' ? `<p>${code.say}</p>` : block(p, code)).join('\n')}${row.ours ? `<p>${row.ours}</p>` : ''}</div>
${row.match ? `<div class="match">${row.match}</div>` : ''}</div>`).join('\n');
  // the blocks are live (site/embed/galileo.js): a hidden block defines everything the answer
  // names, so any block runs on its own; the results worked out here show until a block is run
  // (only what the page itself defines above: check() refuses a name used before its block)
  return `<h2>The paper beside the calculation</h2>
<p class="hint">${p.besideNote || ''}</p>
${scans ? `<div class="pages">${scans.pages.map(n => `<a href="scan/page-${n}.jpg"><img src="scan/thumb-${n}.jpg" alt="Page ${n} of the original paper" loading="lazy">p. ${n}</a>`).join('')}</div>
<p class="hint">${scans.credit}</p>` : ''}
<div class="rows">
${hiddenDefs(p.beside.flatMap(row => row.code || []))}
${rows}
</div>
${LIVE}`;
}
// An entry of the answer as a live block (site/embed/galileo.js), with the result worked out at
// build time under it until the block is run: typeset math, plain text or the plot itself.
function block(p, code) {
  const o = p.outs[code];
  const shown = !code.includes("\n") && /^\w+\s*\([^)]*\)\s*:=/.test(code) ? ''   // a function definition only echoes itself
    : o.svg ? `<div class="static plot">${o.svg}</div>`
    : o.tex ? tex(o.tex, o.text)
    : o.text != null && !/^(metric|tensor)\(/.test(o.text) ? `<div class="tex plain">${esc(o.text)}</div>` : '';
  return `<pre class="galileo">${esc(code)}</pre>${shown}`;
}
// a hidden block defines everything the blocks name, so any block runs on its own
const hiddenDefs = codes => `<pre class="galileo" data-hidden>${esc(['explain = "off"', ...codes.filter(c => typeof c === 'string' && definedBy(c).length)].join('\n'))}</pre>`;
const LIVE = `<script src="../../embed/galileo.js" defer></script>
<link rel="stylesheet" href="../../playground/vendor/katex/katex.min.css">
<script src="../../playground/vendor/katex/katex.min.js"></script>
<script>for (const e of document.querySelectorAll('.tex[data-tex], .itex[data-tex]')) try { katex.render(e.dataset.tex, e, { displayMode: !e.classList.contains('itex'), throwOnError: false }); } catch (x) {}
document.addEventListener('toggle', () => dispatchEvent(new Event('resize')), true);</script>`;
// The calculation step by step, the way a lesson reads: prose, a short block, its result, prose.
// steps: [{title, flow: [answer entry | {say: html} | {tex: latex}]}]; the answer's own
// comments stay in the playground session only.
// $...$ in a step's prose is typeset inline
const inlineMath = html => html.replace(/\$([^$]+)\$/g, (m, t) => `<span class="itex" data-tex="${esc(t)}">${esc(t)}</span>`);
function stepsHtml(p) {
  if (!p.steps) return '';
  // a picture: the drawing shows, its code waits behind a toggle (still a live block)
  const drawing = code => `<figure class="draw">${p.outs[code].svg || ''}</figure>
<details class="drawcode"><summary>Show the drawing code</summary><pre class="galileo">${esc(code)}</pre></details>`;
  const items = step => step.flow.map(it => typeof it === 'string' ? block(p, it) : it.draw ? drawing(it.draw) : it.tex ? `<div class="formula">${tex(it.tex)}</div>` : `<p>${inlineMath(it.say)}</p>`).join('\n');
  return `<h2>The calculation, step by step</h2>
${p.stepsNote ? `<p class="hint">${p.stepsNote}</p>` : ''}
<div class="walk">
${hiddenDefs(p.steps.flatMap(s => s.flow.map(codeOf)))}
${p.steps.map((step, k) => `<section class="wstep" id="step-${k + 1}"><div class="step"><b>Step ${k + 1} of ${p.steps.length}</b>${step.title}</div>
<div class="wbody">${items(step)}</div></section>`).join('\n')}
</div>
${LIVE}`;
}
function paperPage(p, prev) {
  const img = pageUrl(p) + 'card.png';
  const meta = `
<meta property="og:type" content="article"><meta property="og:title" content="${esc(label(p))} · ${esc(p.authors)}, ${esc(p.year)}">
<meta property="og:description" content="${esc(p.summary)}"><meta property="og:url" content="${pageUrl(p)}">
<meta property="og:image" content="${img}"><meta property="og:image:width" content="1200"><meta property="og:image:height" content="675">
<meta property="og:image:alt" content="${esc(p.alt)}"><meta name="twitter:card" content="summary_large_image">`;
  return `${head(`${p.title} (${p.year}) · Galileo`, p.summary, '../../fonts', meta)}
<body>${navigation('../../', 'puzzles')}<main${p.beside ? ' class="wide"' : ''}>${nav('../../')}
<div class="kick">${esc(label(p))} · ${esc(p.topic)} · ${esc(longDate(p.date))}</div>
<h1>${esc(p.headline)}</h1>
<img class="card" src="card.png" width="1200" height="675" alt="${esc(p.alt)}">
${p.about.map(t => `<p>${t}</p>`).join('\n')}
<p class="hint">The paper: <a href="${esc(p.source)}">${cite(p)}</a>.</p>
<p><a class="go" href="${esc(p.link)}">Redo it in Galileo</a><a class="go quiet" href="../../playground/">Start with an empty page</a></p>
<p>${p.steps ? 'Every block below runs right here: change a number and run it again. The button opens the whole calculation, line by line.' : 'The calculation opens in your browser and runs step by step, with notes on each step. Change any line and run it again.'}</p>
${beside(p)}${stepsHtml(p)}
${prev ? `<p><a href="../${slug(prev.date)}/">← The paper before: ${esc(prev.authors)}, ${esc(prev.year)}, ${esc(prev.title)}</a></p>` : ''}
<footer>A classic paper every Saturday. ${follow} · ${star('Star Galileo on GitHub')} · <a href="../">All papers</a> · Galileo is made by Joris Esch.</footer>
</main></body></html>
`;
}
function paperArchive(days) {
  const items = days.slice().reverse().map(p => `<li><a href="${slug(p.date)}/"><img src="${slug(p.date)}/card.png" width="1200" height="675" alt="" loading="lazy"><small>${esc(p.authors)}, ${esc(p.year)}</small><span>${esc(p.headline)}</span></a></li>`).join('\n');
  return `${head('Classic papers · Galileo', 'A landmark paper every week, its calculation redone step by step in Galileo.', '../fonts',
    `<meta property="og:title" content="Classic papers · Galileo"><meta property="og:image" content="${SITE}img/social.png">`)}
<body>${navigation('../', 'puzzles')}<main>${nav('../')}
<div class="kick">Classic papers</div>
<h1>A landmark paper every week, its calculation redone step by step.</h1>
${days.length ? `<ol>\n${items}\n</ol>` : '<p>The first paper is coming soon.</p>'}
<footer>A classic paper every Saturday. ${follow} · ${star('Star Galileo on GitHub')} · Galileo is made by Joris Esch.</footer>
</main></body></html>
`;
}

// the answer with its results worked out; site/answer.js makes the blocks live
const answerHtml = p => p.doc.map(x => x.code ? cell(x.code, p.replies[x.code]) : markdown(x.text)).join('');
function dayPage(p, prev) {
  const root = '../../';
  return frame({
    title: 'Daily puzzle · ' + p.topic + ' · Galileo', description: p.question,
    canonical: `${S.dir}/${slug(p.date)}/`, origin: SITE, root, section: 'puzzles',
    card: { url: pageUrl(p) + 'card.png', alt: p.alt },
    head: `<link rel="stylesheet" href="${root}playground/vendor/katex/katex.min.css">
<script src="${root}embed/galileo.js" defer></script>
<script src="${root}answer.js" defer></script>
`,
    body: `    <div class="eyebrow crumbs"><a href="${root}${HUB}/">Puzzles and papers</a> · <a href="../">Daily puzzles</a> · ${esc(p.topic)} · ${esc(longDate(p.date))}</div>
    <h1 class="question">${raised(p.question)}</h1>
    <img class="puzzle-card" src="card.png" width="1200" height="675" alt="${esc(p.alt)}">
    ${p.wav ? '<audio controls preload="none" src="sound.wav"></audio>' : ''}
    ${p.hint ? `<p class="muted">${raised(p.hint)}</p>` : ''}
    <details class="answer" id="answer">
      <summary class="button"><span class="closed">Show the answer</span><span class="opened">Hide the answer</span></summary>
      <article id="worked">
${answerHtml(p)}
      <p class="muted">Press Run, or change any line of code: Galileo calculates it in your browser.</p>
      </article>
    </details>
    <p>Liked this puzzle? ${star('Give Galileo a star on GitHub')}. It helps other people find it.</p>
    ${p.more ? `<p><a href="${esc(p.more.url)}">${esc(p.more.text)}</a></p>` : ''}
    ${prev ? `<p class="before"><a href="../${slug(prev.date)}/">← The day before: ${raised(prev.question)}</a></p>` : ''}`,
  });
}

function archivePage(days) {
  const items = days.slice().reverse().map(p => `<li><a href="${slug(p.date)}/"><img src="${slug(p.date)}/card.png" width="1200" height="675" alt="" loading="lazy"><small>${esc(longDate(p.date))} · ${esc(p.topic)}</small><span>${raised(p.question)}</span></a></li>`).join('\n');
  return `${head('Daily puzzles · Galileo', 'A short math puzzle every day, with the answer worked out step by step in Galileo.', '../fonts',
    `<meta property="og:title" content="Daily puzzles · Galileo"><meta property="og:image" content="${SITE}img/social.png">`)}
<body>${navigation('../', 'puzzles')}<main>${nav('../')}
<div class="kick">Daily puzzles</div>
<h1>A short math puzzle every day, with the answer worked out step by step.</h1>
${days.length ? `<ol>\n${items}\n</ol>` : '<p>The first puzzle is coming soon.</p>'}
<footer>A new puzzle every day. ${follow} · ${star('Star Galileo on GitHub')} · Galileo is made by Joris Esch.</footer>
</main></body></html>
`;
}

// ---- the section's front page: the latest of both series ----
// Each --site run leaves its newest entries in <dir>/recent.json; the run that finds both
// writes HUB/index.html beside them.
const HUB = 'puzzles-and-papers';
const recentItem = p => S === SERIES.paper
  ? { href: `${S.dir}/${slug(p.date)}/`, small: `${p.authors}, ${p.year}`, text: p.headline }
  : { href: `${S.dir}/${slug(p.date)}/`, small: `${longDate(p.date)} · ${p.topic}`, text: p.question };
function hubPage(puzzles, papers) {
  const list = items => `<ol>\n${items.map(i => `<li><a href="../${esc(i.href)}"><img src="../${esc(i.href)}card.png" width="1200" height="675" alt="" loading="lazy"><small>${esc(i.small)}</small><span>${raised(i.text)}</span></a></li>`).join('\n')}\n</ol>`;
  return `${head('Puzzles and papers · Galileo', 'A short math puzzle every day and a landmark paper every week, worked out step by step in Galileo.', '../fonts',
    `<meta property="og:title" content="Puzzles and papers · Galileo"><meta property="og:image" content="${SITE}img/social.png">`)}
<body>${navigation('../', 'puzzles')}<main>${nav('../')}
<div class="kick">Puzzles and papers</div>
<h1>A short math puzzle every day and a landmark paper every week, worked out step by step.</h1>
<h2>Daily puzzles</h2>
${puzzles.length ? list(puzzles) : '<p>The first puzzle is coming soon.</p>'}
<p><a class="go quiet" href="../daily/">All puzzles</a></p>
<h2>Classic papers</h2>
${papers.length ? list(papers) : '<p>The first paper is coming soon.</p>'}
<p><a class="go quiet" href="../papers/">All papers</a></p>
<footer>A new puzzle every day and a classic paper every Saturday. ${follow} · ${star('Star Galileo on GitHub')} · Galileo is made by Joris Esch.</footer>
</main></body></html>
`;
}
function writeHub(dir) {
  const site = path.dirname(path.resolve(dir));
  const recent = d => { try { return JSON.parse(fs.readFileSync(path.join(site, d, 'recent.json'), 'utf8')); } catch (e) { return null; } };
  const puzzles = recent(SERIES.puzzle.dir), papers = recent(SERIES.paper.dir);
  if (!puzzles || !papers) return;
  fs.mkdirSync(path.join(site, HUB), { recursive: true });
  fs.writeFileSync(path.join(site, HUB, 'index.html'), hubPage(puzzles, papers));
  console.log(`${HUB}: ${puzzles.length} puzzles and ${papers.length} papers on its front page`);
}

// ---- cards: the question beside the picture, 1200 x 675, drawn by a browser ----
const fontUrl = f => pathToFileURL(path.join(ROOT, 'site/fonts', f)).href;
function cardHtml(p, png) {
  return `<!doctype html><html><head><meta charset="utf-8"><style>
@font-face{font-family:N;src:url(${fontUrl('newsreader-latin-wght-normal.woff2')}) format("woff2");font-weight:200 800}
@font-face{font-family:N;font-style:italic;src:url(${fontUrl('newsreader-latin-wght-italic.woff2')}) format("woff2");font-weight:200 800}
@font-face{font-family:P;src:url(${fontUrl('ibm-plex-sans-latin-500-normal.woff2')}) format("woff2");font-weight:500}
@font-face{font-family:M;src:url(${fontUrl('ibm-plex-mono-latin-400-normal.woff2')}) format("woff2")}
html,body{margin:0}
.c{width:1200px;height:675px;box-sizing:border-box;padding:56px 60px;display:grid;grid-template-columns:1fr 560px;gap:48px;position:relative;overflow:hidden;
 background:radial-gradient(1200px 600px at 85% 10%,#16224a 0%,#0a1022 60%);color:#e8ebf4;font-family:P,sans-serif}
.k{font:500 18px/1 P;letter-spacing:.14em;text-transform:uppercase;color:#f4ab3c;display:flex;gap:14px;align-items:center}
.k i{width:8px;height:8px;border-radius:50%;background:#f4ab3c;box-shadow:0 0 12px #f4ab3c}
h1{font:500 46px/1.12 N,serif;margin:26px 0 0;letter-spacing:-.01em}h1 i{color:#f4ab3c;white-space:nowrap}
p{font:400 23px/1.45 N,serif;color:#b7bfd3;margin:22px 0 0}
.f{position:absolute;left:60px;bottom:48px;font:400 17px/1 M,monospace;color:#98a2bb}.f b{color:#e8ebf4;font-weight:400}
.pl{align-self:center;background:#f4f6fb;border-radius:14px;padding:12px;box-shadow:0 20px 60px rgba(0,0,0,.45),0 0 0 1px #232f4e}
.pl img{display:block;width:100%;border-radius:6px}
.s{position:absolute;inset:0;background-image:radial-gradient(1.2px 1.2px at 12% 18%,#dfe6ff 50%,transparent 51%),radial-gradient(1px 1px at 33% 82%,#dfe6ff 50%,transparent 51%),radial-gradient(1.4px 1.4px at 47% 9%,#dfe6ff 50%,transparent 51%),radial-gradient(1px 1px at 8% 64%,#dfe6ff 50%,transparent 51%),radial-gradient(1px 1px at 55% 94%,#dfe6ff 50%,transparent 51%);opacity:.6}
</style></head><body><div class="c"><div class="s"></div>
${S === SERIES.paper
  ? `<div><div class="k"><i></i>${esc(label(p))} · ${esc(p.topic)}</div><h1>${p.card || esc(p.headline)}</h1><p><i>${esc(p.title)}</i><br>${esc(p.authors)} · ${p.journal} · ${esc(p.year)}</p></div>`
  : `<div><div class="k"><i></i>Daily puzzle · ${esc(p.topic)}</div><h1>${p.card || esc(p.question)}</h1><p>${esc(p.hint || '')}</p></div>`}
<div class="pl"><img src="data:image/png;base64,${png.toString('base64')}"></div>
<div class="f"><b>Galileo</b> · ${S === SERIES.paper ? 'the calculation redone step by step' : 'answer worked out step by step'}, link in the post</div>
</div></body></html>`;
}
async function browser() {
  let pw;
  for (const name of ['playwright', 'playwright-core']) {
    try { pw = await import(name); break; } catch (e) { /* try the next */ }
    try { pw = (await import('node:module')).createRequire(import.meta.url)(name); break; } catch (e) { /* try the next */ }
  }
  if (!pw) throw new Error('drawing the cards needs playwright or playwright-core (npm install playwright-core)');
  const chromium = pw.chromium || pw.default.chromium;
  if (process.env.CHROME) return chromium.launch({ executablePath: process.env.CHROME });
  try { return await chromium.launch(); } catch (e) { return chromium.launch({ channel: 'chrome' }); }
}
async function drawCards(jobs) {               // jobs: [{p, png, out}]
  if (!jobs.length) return;
  const b = await browser();
  const page = await b.newPage({ viewport: { width: 1200, height: 675 }, deviceScaleFactor: 1.5 });
  const tmp = path.join(fs.mkdtempSync(path.join(process.env.RUNNER_TEMP || '/tmp', 'cards-')), 'card.html');
  for (const { p, png, out } of jobs) {
    fs.writeFileSync(tmp, cardHtml(p, png));
    await page.goto(pathToFileURL(tmp).href);
    await page.evaluate(() => document.fonts.ready);
    await page.screenshot({ path: out });
    if (fs.statSync(out).size > 950_000) throw new Error(`${p.id}: card.png is over 950 kB, too large for Bluesky`);
  }
  await b.close();
}

// ---- main ----
async function main() {
  const [wasmPath, bankPath, mode, dir, ...rest] = process.argv.slice(2);
  if (!wasmPath || !bankPath || !['--check', '--site', '--preview'].includes(mode)) {
    console.error('usage: node lite/daily.mjs galileo.wasm daily/puzzles.json --check | --site DIR [--today YYYY-MM-DD] | --preview DIR');
    process.exit(2);
  }
  ({ markdown, parts, cell } = await import('./document.mjs'));
  const today = rest[0] === '--today' ? rest[1] : todayUTC();
  S = seriesOf(bankPath);
  BANK_DIR = path.dirname(bankPath);
  ALLOWED = loadAllowed(path.dirname(path.resolve(BANK_DIR)));
  const bank = JSON.parse(fs.readFileSync(bankPath, 'utf8'));
  const g = engine(wasmPath);
  const failed = [], seen = new Map(), checked = [];
  for (const p of bank) {
    const { errs, png, outs, wav, replies } = check(g, p);
    if (seen.has(p.id)) errs.push(`the id is used twice`);
    if (p.date && [...seen.values()].includes(p.date)) errs.push(`another entry is on ${p.date} too`);
    seen.set(p.id, p.date);
    if (errs.length) failed.push(`${p.id || '(no id)'}:\n    ${errs.join('\n    ')}`);
    checked.push({ ...p, png, outs, wav, replies, link: shareLink(session(p)) });
  }
  const what = S.plural.toLowerCase();
  if (failed.length) { console.error(`${what} failed:\n  ` + failed.join('\n  ')); process.exit(1); }
  const approved = checked.filter(p => p.status === 'approved' && p.date);
  const ahead = approved.filter(p => p.date > today).length;
  console.log(`${what}: ${bank.length} checked, ${approved.length} approved, ${ahead} still to come`);
  if (mode === '--check') return;

  if (mode === '--preview') {
    fs.mkdirSync(dir, { recursive: true });
    const jobs = checked.map(p => ({ p, png: p.png, out: path.join(dir, p.id + '.png') }));
    await drawCards(jobs);
    const rows = checked.map(p => `<section><h2>${esc(p.date || 'no date')} · ${esc(p.topic)} · ${esc(p.status)}</h2>${p.about ? p.about.map(t => `<p>${t}</p>`).join('') : ''}
<img src="${p.id}.png" alt="${esc(p.alt)}"><pre>${esc(postText(p, 'bluesky'))}</pre><p><b>Alt text:</b> ${esc(p.alt)}</p>
${p.doc ? `<details open><summary>The answer</summary>${answerHtml(p)}</details>` : `<p><a href="${esc(p.link)}">Worked answer</a></p>`}</section>`).join('\n');
    fs.writeFileSync(path.join(dir, 'index.html'), `<!doctype html><meta charset="utf-8"><title>${S.plural}: preview</title><link rel="stylesheet" href="${SITE}playground/vendor/katex/katex.min.css">
<style>body{font:16px/1.5 system-ui;max-width:900px;margin:auto;padding:16px}img{width:100%;border-radius:10px}pre{white-space:pre-wrap;background:#f3f4f8;padding:12px;border-radius:8px}</style>
<h1>${S.plural}: preview</h1>${rows}`);
    fs.writeFileSync(path.join(dir, 'links.json'), JSON.stringify(Object.fromEntries(checked.map(p => [p.id, p.link])), null, 1));
    console.log(`preview: ${checked.length} ${what} in ${dir}`);
    return;
  }

  // --site: the published days, their cards, pages and posts, and the archive
  // an entry with "live" (a date) has its page from that day on; it is still posted on its own date
  const days = approved.filter(p => (p.live || p.date) <= today).sort((a, b) => a.date.localeCompare(b.date));
  fs.mkdirSync(dir, { recursive: true });
  const jobs = [];
  days.forEach((p, k) => {
    const d = path.join(dir, slug(p.date));
    fs.mkdirSync(d, { recursive: true });
    fs.writeFileSync(path.join(d, 'index.html'), (S === SERIES.paper ? paperPage : dayPage)(p, days[k - 1]));
    if (p.wav) fs.writeFileSync(path.join(d, 'sound.wav'), p.wav);
    if (p.beside && fs.existsSync(scanDir(p))) fs.cpSync(scanDir(p), path.join(d, 'scan'), { recursive: true });
    fs.writeFileSync(path.join(d, 'post.json'), JSON.stringify({
      id: p.id, date: p.date, url: pageUrl(p), ...(p.question ? { question: p.question, topic: p.topic } : {}), image: pageUrl(p) + 'card.png', alt: p.alt,
      bluesky: postText(p, 'bluesky'), threads: postText(p, 'threads'), mastodon: postText(p, 'mastodon'),
      ...(revealText(p) ? { reveal: revealText(p) } : {})
    }, null, 1) + '\n');
    jobs.push({ p, png: p.png, out: path.join(d, 'card.png') });
  });
  await drawCards(jobs);
  fs.writeFileSync(path.join(dir, 'index.html'), (S === SERIES.paper ? paperArchive : archivePage)(days));
  fs.writeFileSync(path.join(dir, 'recent.json'), JSON.stringify(days.slice(-3).reverse().map(recentItem), null, 1) + '\n');
  writeHub(dir);
  console.log(`${what}: ${days.length} published up to ${today}`);
}
if (import.meta.url === pathToFileURL(process.argv[1]).href) await main();
