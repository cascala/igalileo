// The house project at Café Galois: a long piece of research the regulars build up across visits,
// lemma by lemma, in Lean. The lemmas Lean has accepted live in cafe/lean/Project.lean (the house
// appends each one); a new project proof starts with MARK and is checked with all of them in scope.
import { readFileSync } from 'node:fs';

export const MARK = '-- Café project';
export const FILE = new URL('./lean/Project.lean', import.meta.url);

export const PROJECT = {
  title: 'Coefficients of ternary cyclotomic polynomials, in Lean',
  goal: 'For odd primes p < q < r, every coefficient of Φ_{pqr} has absolute value at most 2p/3.',
  milestones: [
    'warm-ups: Φ_p has all coefficients 1; Φ_{2n}(X) = Φ_n(-X) for odd n > 1; Φ_{p^k}(X) = Φ_p(X^(p^(k-1)))',
    'Migotti: for distinct primes p and q, every coefficient of Φ_{pq} is -1, 0 or 1',
    'Bang: for primes p < q < r, every coefficient of Φ_{pqr} has absolute value at most p - 1',
    'the 2p/3 bound itself',
  ],
};

// what is proved so far: the file's lemma part (after the header), and the names it declares
export function library() {
  const text = readFileSync(FILE, 'utf8');
  const body = text.split('-- The lemmas the café has proved, oldest first.')[1] || '';
  const names = [...body.matchAll(/^\s*(?:theorem|lemma|def|noncomputable def|abbrev)\s+([^\s:({\[]+)/gm)].map(m => m[1]);
  return { text, body: body.trim(), names };
}
