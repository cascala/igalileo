// Checks the café's Lean proofs: node check.mjs pending.json results.json
// pending.json is [{ id, who, lean }] (from the café's admin action lean_pending). Each proof is
// screened, then compiled by `lean` against the pinned Mathlib in a box: no network, as a user who
// cannot write anywhere that matters, with a time limit. The verdict is "checked" when Lean
// compiles it with no errors and no sorry, "failed" otherwise, with a short note.
// LEAN_CMD is the command that runs lean in its box (the workflow sets it); without it, this runs
// `lake env lean` from cafe/lean (for a local try).
import { readFileSync, writeFileSync, mkdtempSync, chmodSync } from 'node:fs';
import { spawnSync } from 'node:child_process';
import { join } from 'node:path';
import { tmpdir } from 'node:os';

const [pendingFile, resultsFile] = process.argv.slice(2);
const pending = JSON.parse(readFileSync(pendingFile, 'utf8'));
const SECONDS = Number(process.env.LEAN_SECONDS || 300);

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
  const source = /^\s*import\s/m.test(lean) ? lean : `import Mathlib\n\n${lean}`;
  const file = join(dir, `p${id}.lean`);
  writeFileSync(file, source);
  chmodSync(file, 0o644);
  const cmd = (process.env.LEAN_CMD || 'lake env lean').split(' ').filter(Boolean);
  const r = spawnSync('timeout', [String(SECONDS), ...cmd, file], { encoding: 'utf8', maxBuffer: 1 << 24 });
  const out = `${r.stdout || ''}${r.stderr || ''}`.replaceAll(file, `line ${id}`).replaceAll(dir, '');
  if (r.status === 124) return { id, verdict: 'failed', note: `Lean ran out of time (${SECONDS} s).` };
  const firstError = out.split('\n').find(l => /error:/.test(l));
  if (r.status !== 0 || firstError) return { id, verdict: 'failed', note: (firstError || out.trim().split('\n')[0] || `lean exited with ${r.status}`).replace(/^[^:]*:\d+:\d+:\s*/, '').slice(0, 280) };
  if (/declaration uses 'sorry'/.test(out)) return { id, verdict: 'failed', note: 'uses sorry' };
  return { id, verdict: 'checked' };
});
writeFileSync(resultsFile, JSON.stringify(results, null, 2));
for (const r of results) console.log(`line ${r.id}: ${r.verdict}${r.note ? ` (${r.note})` : ''}`);
