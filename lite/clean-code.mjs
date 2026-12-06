// The clean-code check for Galileo code on the site: lessons, daily puzzles and classic papers.
// Two of the writing rules (cascala/galileo skills/galileo/references/style.md) can be checked
// by machine, as a heuristic:
//
//   1. Chain results; never retype one. A number that an earlier step printed must not be
//      typed again in a later step; the later step takes it from the variable holding it.
//   2. Name every number used three times or more, once, before its first use. These do not
//      count: 0, 1, 2 and other single digits, exponents and bases (x^3, 10^-6), positions
//      (v(3), F(:, 1) when v and F are variables), digit counts (eval(x, 4)), seeds, entries
//      of a typed list or matrix (data), the parts of a typed fraction (3/100), and a number
//      on its own on the right of an assignment (n = 100 is the naming itself).
//
// Given data may be typed, so a number typed before any step printed it is never "retyped".
// A deliberate exception is listed in the content repository's clean-code.json, so pages stay
// free of markers:
//
//   { "examples/statistics/03-tests.ipynb": { "1.96": "the textbook critical value, given" },
//     "daily/puzzles.json#leaf-area": { "0.5": "..." } }
//
// Keys are paths relative to the content root (a puzzle or paper is <bank>#<id>), values map a
// number, exactly as typed, to the reason it is allowed. An entry that no longer matches any
// finding is itself reported, so the list cannot go stale.
//
//   node lite/clean-code.mjs <content-root> [notebook.ipynb ...]     check notebooks (saved results)
//
// Without notebooks, every examples/*.ipynb and examples/*/*.ipynb under the root is checked.
// daily.mjs runs the same check on every puzzle and paper with the results it computes.
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

// numbers that never count: structural
const SMALL = new Set(['0', '1', '2']);
// a printed number typed again in one of these roles is not a copied result
const RETYPE_OK = new Set(['small', 'digit', 'exponent', 'position', 'digits']);

// the code without comments and strings, so that only the code's own numbers are seen
function bare(code) {
  let out = '', i = 0;
  while (i < code.length) {
    const c = code[i];
    if (c === '"') { const j = code.indexOf('"', i + 1); out += '""'; i = j < 0 ? code.length : j + 1; continue; }
    if (c === '/' && code[i + 1] === '/') { const j = code.indexOf('\n', i); i = j < 0 ? code.length : j; continue; }
    out += c; i++;
  }
  return out;
}

const NUM = /(?<![\w.])(\d+(?:\.\d*)?(?:[eE][-+]?\d+)?|\.\d+(?:[eE][-+]?\d+)?)(?![\w.])/y;
const norm = s => { const x = Number(s); return Number.isFinite(x) ? String(x) : s; };

// The numbers typed in a piece of code, with whether each one is structural.
// vars: the names assigned as values so far (so v(3) is a position, f(3) a call).
export function typedNumbers(code, vars) {
  const s = bare(code), found = [];
  // the brackets open at each point: { name before "(", "[" for a list, the argument number }
  const stack = [];
  for (let i = 0; i < s.length;) {
    const c = s[i];
    if (c === '(' || c === '[') {
      const before = c === '(' ? (s.slice(0, i).match(/([A-Za-z_][\w.]*)\s*$/) || [])[1] : '[';
      stack.push({ name: before || '', arg: 0 }); i++; continue;
    }
    if (c === ')' || c === ']') { stack.pop(); i++; continue; }
    if (c === ',' && stack.length) { stack[stack.length - 1].arg++; i++; continue; }
    if (c === '\n' || c === ';') { if (!stack.length || stack[stack.length - 1].name !== '[') stack.length = 0; i++; continue; }
    NUM.lastIndex = i;
    const m = NUM.exec(s);
    if (!m || m.index !== i) {
      // skip a whole name, so the digits in x2 or r10 are not numbers
      const w = /^[A-Za-z_]\w*/.exec(s.slice(i));
      i += w ? w[0].length : 1; continue;
    }
    i += m[0].length;
    const text = m[1], value = norm(text), top = stack[stack.length - 1];
    const before = s.slice(Math.max(0, m.index - 4), m.index);
    const after = s.slice(i, i + 3);
    const why =
      SMALL.has(value) ? 'small'
      // naming a number is what the rule asks for: n = 100, m = 0.5 kg
      : !stack.length && /(^|[;\n])\s*[A-Za-z_]\w*\s*=\s*-?\s*$/.test(s.slice(0, m.index)) && /^\s*([A-Za-z_]\w*(\^-?\d+)?\s*)*($|[;\n])/.test(s.slice(i)) ? 'named'
      // single digits are too common to count (polynomial coefficients, small sizes, loop ends)
      : /^\d$/.test(text) ? 'digit'
      // 10 as a base: 10^k, 10^-6
      : /^\s*\^/.test(after) ? 'base'
      : /\^\s*\(?\s*-?\s*$/.test(before) ? 'exponent'
      : top && top.name !== '[' && vars.has(top.name) && !/\./.test(text) ? 'position'
      // eval(x, 4) and round(x, 2): a number of digits; seed(7): a seed
      : top && ((/^(eval|round)$/.test(top.name) && top.arg === 1) || top.name === 'seed') ? 'digits'
      // a list or matrix typed out is data
      : stack.some(f => f.name === '[') ? 'data'
      // an exact fraction typed as a/b: its parts are the fraction, not two numbers
      : /\d\s*\/\s*$/.test(before) || /^\s*\/\s*\d/.test(after) ? 'fraction'
      : null;
    found.push({ text, value, structural: !!why, why });
  }
  return found;
}

// names a piece of code assigns as values: x = ..., [a, b] = ... (not f(x) := ...)
export function assigned(code) {
  const names = [];
  for (const line of bare(code).split(/[\n;]/)) {
    let m = /^\s*([A-Za-z_]\w*)\s*(?:\([^)]*\))?\s*=(?!=)/.exec(line);
    if (m && !/\(/.test(line.slice(0, line.indexOf('=')))) names.push(m[1]);
    m = /^\s*\[([^\]]+)\]\s*=(?!=)/.exec(line);
    if (m) for (const n of m[1].split(/[\s,]+/)) if (/^[A-Za-z_]\w*$/.test(n)) names.push(n);
  }
  return names;
}

// Numbers an output shows, which a later step must not retype. Only numbers that would not
// plausibly be typed by coincidence: a whole number of three digits or more that is not round
// (100, 500, 2000 are typed as data all the time), or a decimal with three significant digits.
export function shownNumbers(text) {
  const out = new Set();
  if (!text) return out;
  for (const m of String(text).matchAll(new RegExp(NUM.source, "g"))) {
    const t = m[1];
    if (/[.eE]/.test(t)) {
      const digits = t.replace(/[eE].*$/, '').replace('.', '').replace(/^0+/, '').replace(/0+$/, '');
      if (digits.length >= 3) out.add(norm(t));
    } else if (t.replace(/^0+/, '').length >= 3 && !/0$/.test(t)) out.add(norm(t));
  }
  return out;
}

// steps: [{ code, out, where }] in order (out: the text a step shows, or undefined).
// Returns findings: { rule: 'retyped' | 'repeated', number, where, text }.
export function checkSteps(steps) {
  const vars = new Set(), typed = new Set(), printed = new Map(), counts = new Map(), findings = [];
  for (const st of steps) {
    for (const n of assigned(st.code)) vars.add(n);
    const nums = typedNumbers(st.code, vars);
    for (const n of nums) {
      if (printed.has(n.value) && !typed.has(n.value) && !RETYPE_OK.has(n.why))
        findings.push({ rule: 'retyped', number: n.text, where: st.where,
          text: `${n.text} is retyped from the result of "${printed.get(n.value)}"; take it from the variable that holds it` });
      if (!n.structural) {
        const c = counts.get(n.value) || { n: 0, text: n.text, where: st.where };
        c.n++; counts.set(n.value, c);
      }
    }
    for (const n of nums) typed.add(n.value);
    for (const v of shownNumbers(st.out)) if (!printed.has(v)) printed.set(v, short(st.code));
  }
  for (const [, c] of counts) if (c.n >= 3)
    findings.push({ rule: 'repeated', number: c.text, where: c.where,
      text: `${c.text} is typed ${c.n} times; name it once before its first use` });
  return findings;
}
const short = code => { const l = code.trim().split('\n')[0]; return l.length > 60 ? l.slice(0, 57) + '...' : l; };

// ---- exceptions ----
export function loadAllowed(root) {
  const f = path.join(root, 'clean-code.json');
  return fs.existsSync(f) ? JSON.parse(fs.readFileSync(f, 'utf8')) : {};
}
// The findings left after the allowed exceptions, and the exceptions nothing used.
export function judge(key, findings, allowed) {
  const allow = allowed[key] || {}, used = new Set();
  const left = findings.filter(f => { if (f.number in allow) { used.add(f.number); return false; } return true; });
  const stale = Object.keys(allow).filter(n => !used.has(n));
  return { left, stale };
}
export const report = (key, { left, stale }) => [
  ...left.map(f => `${key}: ${f.where ? f.where + ': ' : ''}${f.text}`),
  ...stale.map(n => `${key}: clean-code.json allows ${n}, but nothing here needs it; remove it`),
];

// ---- notebooks, with their saved results ----
const textOf = o => {
  if (o.output_type === 'stream') return [].concat(o.text || []).join('');
  if (!o.data || o.data['text/markdown'] || o.data['image/svg+xml'] || o.data['application/vnd.plotly.v1+json']) return '';
  return [].concat(o.data['text/plain'] || []).join('');
};
export function notebookSteps(nb) {
  const steps = [];
  let k = 0;
  for (const c of nb.cells) if (c.cell_type === 'code') {
    k++;
    const code = [].concat(c.source).join('');
    steps.push({ code, out: (c.outputs || []).map(textOf).join('\n'), where: `cell ${k} (${short(code)})` });
  }
  return steps;
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const root = path.resolve(process.argv[2] || '.');
  let files = process.argv.slice(3);
  if (!files.length) {
    const ex = path.join(root, 'examples');
    files = fs.readdirSync(ex).flatMap(d => d.endsWith('.ipynb') ? [path.join(ex, d)]
      : fs.statSync(path.join(ex, d)).isDirectory() ? fs.readdirSync(path.join(ex, d)).filter(f => f.endsWith('.ipynb')).map(f => path.join(ex, d, f)) : []);
  }
  const allowed = loadAllowed(root), problems = [];
  for (const f of files.sort()) {
    const key = path.relative(root, path.resolve(f)).split(path.sep).join('/');
    problems.push(...report(key, judge(key, checkSteps(notebookSteps(JSON.parse(fs.readFileSync(f, 'utf8')))), allowed)));
  }
  for (const p of problems) console.log(p);
  console.log(`clean code: ${files.length} notebooks, ${problems.length} problem${problems.length === 1 ? '' : 's'}`);
  process.exit(problems.length ? 1 : 0);
}
