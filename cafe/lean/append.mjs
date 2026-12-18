// Appends the accepted house-project lemmas to Project.lean: node append.mjs results.json
// Proofs are checked side by side against the same library, so two can prove the same lemma in one
// run; a proof that declares a name the library already has is left out (a duplicate would break
// every later check). Prints how many were added.
import { readFileSync, appendFileSync } from 'node:fs';

const FILE = new URL('./Project.lean', import.meta.url);
const NAME = /^\s*(?:private\s+|protected\s+)?(?:theorem|lemma|def|noncomputable def|abbrev|instance)\s+([^\s:({\[]+)/gm;
const names = text => [...text.matchAll(NAME)].map(m => m[1]);

const results = JSON.parse(readFileSync(process.argv[2], 'utf8'));
const have = new Set(names(readFileSync(FILE, 'utf8')));
let added = 0;
for (const r of results) {
  if (r.verdict !== 'checked' || !r.project) continue;
  const declared = names(r.lean);
  if (declared.some(n => have.has(n))) continue;
  appendFileSync(FILE, `\n-- line ${r.id} at the café\n${r.lean}\n`);
  declared.forEach(n => have.add(n));
  added++;
}
console.log(added);
