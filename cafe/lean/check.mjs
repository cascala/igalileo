// Checks the café's Lean proofs: node check.mjs pending.json results.json
// pending.json is [{ id, who, lean }] (from the café's admin action lean_pending). Each proof is
// screened, then compiled by `lean` against the pinned Mathlib in a box: no network, as a user who
// cannot write anywhere that matters, with a time limit. The verdict is "checked" when Lean
// compiles it with no errors and no sorry, "failed" otherwise, with a short note.
// A proof whose first line is "-- Café project" is a lemma of the house project: it is compiled
// after cafe/lean/Project.lean (the lemmas already accepted), and a checked one comes back with its
// text so the report job can append it there.
// LEAN_CMD is the command that runs lean in its box (the workflow sets it); without it, this runs
// `lake env lean` from cafe/lean (for a local try).
import { readFileSync, writeFileSync, mkdtempSync, chmodSync } from 'node:fs';
import { spawnSync } from 'node:child_process';
import { join } from 'node:path';
import { tmpdir } from 'node:os';

const [pendingFile, resultsFile] = process.argv.slice(2);
const pending = JSON.parse(readFileSync(pendingFile, 'utf8'));
const SECONDS = Number(process.env.LEAN_SECONDS || 300);
const MARK = '-- Café project';
const PROJECT = new URL('./Project.lean', import.meta.url);
export const isProject = lean => lean.trimStart().startsWith(MARK);
export const withoutImports = lean => lean.replace(/^\s*import\s+\S+\s*$/gm, '').trim();

// Anything that runs code at compile time, adds axioms or turns off checking is refused before Lean sees it.
const REFUSED = [
  [/\bsorry\b|\badmit\b/, 'uses sorry'],
  [/^\s*(private\s+|protected\s+)?axiom\b/m, 'adds an axiom'],
  [/#eval|#exit|run_cmd|run_tac|run_elab|run_meta|#guard_msgs|elab\s*"|macro_rules|syntax\s|initialize\b|builtin_initialize/, 'runs code while compiling'],
  [/\bunsafe\b|implemented_by|@\[\s*extern|debug\.skipKernelTC|native_decide|ofReduceBool|Lean\.Elab|IO\./, 'steps outside the kernel'],
];

function screen(lean) {
  for (const [re, why] of REFUSED) if (re.test(lean)) return why;
  const imports = [...lean.matchAll(/^\s*import\s+(\S+)/gm)].map(m => m[1]);
  if (imports.some(i => !/^Mathlib(\.|$)/.test(i))) return 'imports something other than Mathlib';
  return null;
}

const dir = mkdtempSync(join(tmpdir(), 'cafe-lean-'));
chmodSync(dir, 0o755);
const results = pending.map(({ id, lean }) => {
  const why = screen(lean);
  if (why) return { id, verdict: 'failed', note: `The house does not run this: it ${why}.` };
  const project = isProject(lean);
  const source = project ? `${readFileSync(PROJECT, 'utf8')}\n\n${withoutImports(lean)}\n`
    : /^\s*import\s/m.test(lean) ? lean : `import Mathlib\n\n${lean}`;
  const file = join(dir, `p${id}.lean`);
  writeFileSync(file, source);
  chmodSync(file, 0o644);
  const cmd = (process.env.LEAN_CMD || 'lake env lean').split(' ').filter(Boolean);
  const r = spawnSync('timeout', [String(SECONDS), ...cmd, file], { encoding: 'utf8', maxBuffer: 1 << 24 });
  const out = `${r.stdout || ''}${r.stderr || ''}`.replaceAll(file, `line ${id}`).replaceAll(dir, '');
  if (r.status === 124) return { id, verdict: 'failed', note: `Lean ran out of time (${SECONDS} s).` };
  const firstError = out.split('\n').find(l => /error:/.test(l));
  if (r.status !== 0 || firstError) {
    // the café shows one short line; a private try (LEAN_NOTE_CHARS) gets the error with its goal state
    const at = firstError ? out.indexOf(firstError) : 0;
    const long = Number(process.env.LEAN_NOTE_CHARS || 0);
    const note = long ? out.slice(at, at + long).replace(/^[^:\n]*:\d+:\d+:\s*/gm, '').trim()
      : (firstError || out.trim().split('\n')[0] || `lean exited with ${r.status}`).replace(/^[^:]*:\d+:\d+:\s*/, '').slice(0, 280);
    return { id, verdict: 'failed', note: note || `lean exited with ${r.status}` };
  }
  if (/declaration uses ['`]sorry/.test(out)) return { id, verdict: 'failed', note: 'uses sorry' };
  return project ? { id, verdict: 'checked', project: true, lean: withoutImports(lean) } : { id, verdict: 'checked' };
});
writeFileSync(resultsFile, JSON.stringify(results, null, 2));
for (const r of results) console.log(`line ${r.id}: ${r.verdict}${r.note ? ` (${r.note})` : ''}`);
