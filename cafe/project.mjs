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
    'Bang: for primes p < q < r, every coefficient of Φ_{pqr} has absolute value at most p - 1 (done, with Kaplan\'s lemma and Kaplan\'s reduction)',
    'the 2p/3 bound itself (done for p = 3 and p = 5 through Bzdęga\'s bound)',
  ],
};

// The road, one Lean statement at a time (the bartender keeps it). The next target is the first one
// the library does not have yet; its hint says which Mathlib facts or earlier lemmas get it done.
export const STEPS = [
  { name: 'cyclotomic_prime_coeff_below_p_eq_one', statement: 'theorem cyclotomic_prime_coeff_below_p_eq_one (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : i < p) : (cyclotomic p ℤ).coeff i = 1' },
  { name: 'cyclotomic_prime_coeff_ge_p_eq_zero', statement: 'theorem cyclotomic_prime_coeff_ge_p_eq_zero (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : p ≤ i) : (cyclotomic p ℤ).coeff i = 0' },
  { name: 'cyclotomic_prime_mul_prime_identity', statement: 'theorem cyclotomic_prime_mul_prime_identity (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) : cyclotomic (p * q) ℤ * (X ^ p - 1) * (X ^ q - 1) = (X ^ (p * q) - 1) * (X - 1)' },
  { name: 'cyclotomic_pq_coeff_rec', statement: 'theorem cyclotomic_pq_coeff_rec (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) (k : ℕ) : (cyclotomic (p * q) ℤ).coeff k = (if q ≤ k then (cyclotomic (p * q) ℤ).coeff (k - q) else 0) - ((X - 1) * ∑ i ∈ Finset.range q, (X : ℤ[X]) ^ (p * i)).coeff k' },
  { name: 'geom_pow_coeff', statement: 'theorem geom_pow_coeff (p q m : ℕ) (hp : 0 < p) : (∑ i ∈ Finset.range q, (X : ℤ[X]) ^ (p * i)).coeff m = if p ∣ m ∧ m / p < q then 1 else 0',
    hint: 'Push coeff through the sum (map_sum with lcoeff, as in cyclotomic_prime_coeff_below_p_eq_one), then coeff_X_pow; at most one i has p * i = m (Finset.sum_ite_eq).' },
  { name: 'pq_residues_distinct', statement: 'theorem pq_residues_distinct (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) (j₁ j₂ : ℕ) (h₁ : j₁ < p) (h₂ : j₂ < p) (h : j₁ * q ≡ j₂ * q [MOD p]) : j₁ = j₂',
    hint: 'q is coprime to p (Nat.coprime_primes), so cancel q (Nat.ModEq.cancel_right_of_coprime), then two residues below p that agree mod p are equal (Nat.ModEq.eq_of_lt_of_lt or Nat.mod_eq_of_lt).' },
  { name: 'migotti', statement: 'theorem migotti (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) (k : ℕ) : (cyclotomic (p * q) ℤ).coeff k ∈ ({-1, 0, 1} : Set ℤ)',
    hint: 'Unroll cyclotomic_pq_coeff_rec: c_k is minus the sum over j ≤ k/q of a_(k-jq), where a = coeff of (X - 1) * G and G = sum of X^(p i) (geom_pow_coeff): a_m = [p ∣ m-1] - [p ∣ m] within range. For k < pq the j that reach k - jq ≡ 0 (or ≡ 1) mod p are at most one each (pq_residues_distinct), so c_k is in {-1, 0, 1}; above the degree c_k = 0.' },
  { name: 'cyclotomic_two_mul_odd', statement: 'theorem cyclotomic_two_mul_odd (n : ℕ) (hn : Odd n) (h1 : 1 < n) : cyclotomic (2 * n) ℤ = (cyclotomic n ℤ).comp (-X)',
    hint: 'cyclotomic_expand_eq_cyclotomic_mul with p = 2 gives expand 2 Φ_n = Φ_2n * Φ_n; substituting -X into it gives Φ_2n(-X) * Φ_n(-X) too. Compare roots or degrees, or use that Φ_n(-X) is monic of degree φ(n) with -ζ as roots.' },
  { name: 'cyclotomic_pqr_mul', statement: 'theorem cyclotomic_pqr_mul (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] (hpr : p ≠ r) (hqr : q ≠ r) : cyclotomic (p * q * r) ℤ * cyclotomic (p * q) ℤ = expand ℤ r (cyclotomic (p * q) ℤ)',
    hint: 'Mathlib: cyclotomic_expand_eq_cyclotomic_mul (hp : r.Prime) (hdiv : ¬ r ∣ n) gives expand r (Φ_n) = Φ_(n*r) * Φ_n; take n = p*q and show r does not divide p*q (Nat.Prime.dvd_mul, primes distinct). Reorder p*q*r = p*q * r.' },
  { name: 'cyclotomic_pqr_kaplan', statement: 'theorem cyclotomic_pqr_kaplan (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : cyclotomic (p * q * r) ℤ * (X ^ (p * q) - 1) * (X - 1) = expand ℤ r (cyclotomic (p * q) ℤ) * (X ^ p - 1) * (X ^ q - 1)' },
  { name: 'kaplan_formula', statement: 'theorem kaplan_formula (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (f : ℕ → ℕ) (hf : ∀ n, f n < p * q ∧ r * f n ≡ n [MOD p * q]) (k : ℕ) : (cyclotomic (p * q * r) ℤ).coeff k = ∑ m ∈ Finset.range p, (kaplanB p q r f k m - kaplanB p q r f k (m + q))',
    hint: 'Kaplan\'s lemma (2007). kaplanB p q r f k t is the coefficient a_pq(f (k - t)) of Φ_pq when t ≤ k and r f(k - t) ≤ k - t, else 0 (kaplanB_alt gives Kaplan\'s own gate r f ≤ k).' },
  { name: 'bang', statement: 'theorem bang (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] (hpq : p < q) (hqr : q < r) (k : ℕ) : |(cyclotomic (p * q * r) ℤ).coeff k| ≤ (p : ℤ) - 1',
    hint: 'Bang (1895), from kaplan_formula: each of the p terms is -1, 0 or 1 (cyclotomic_pq_coeff_no_opposite\' mod q), and they cannot all be 1 (or all -1): the residues mod p of the indices would make a nonempty proper subset of ZMod p closed under a nonzero shift (zmod_shift_absurd).' },
  { name: 'cyclotomic_pqr_coeffs_eq_of_modEq', statement: 'theorem cyclotomic_pqr_coeffs_eq_of_modEq (p q r s : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact s.Prime] (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≡ s [MOD p * q]) (hrb : p * q ≤ r) (hsb : p * q ≤ s) : Set.range (cyclotomic (p * q * r) ℤ).coeff = Set.range (cyclotomic (p * q * s) ℤ).coeff',
    hint: 'Kaplan\'s reduction: cyclotomic_pqr_kaplan_reduction maps index k for r to s * (k / r) + j with j the residue that keeps k mod pq.' },
  { name: 'two_thirds_p3', statement: 'theorem two_thirds_p3 (q r : ℕ) [Fact q.Prime] [Fact r.Prime] (h3q : 3 < q) (hqr : q < r) (k : ℕ) : 3 * |(cyclotomic (3 * q * r) ℤ).coeff k| ≤ 2 * 3',
    hint: 'The bound for p = 3 is Bang\'s: use bang with p = 3 (Fact (Nat.Prime 3) is an instance as Nat.fact_prime_three).' },
  { name: 'bzdega', statement: 'theorem bzdega (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (n : ℕ) (hn : n < p * q * r) : (cyclotomic (p * q * r) ℤ).coeff n ≤ ∑ x ∈ Finset.range p, bzU p (max (bzi p q) (bzi p r)) (min (bzi p q) (bzi p r)) (n / (q * r)) x ∧ -(cyclotomic (p * q * r) ℤ).coeff n ≤ ∑ x ∈ Finset.range p, bzL p (max (bzi p q) (bzi p r)) (min (bzi p q) (bzi p r)) (n / (q * r)) x',
    hint: 'Bzdęga (2010), done by the house: Bloom\'s formula writes the coefficient as p four-term counts, each bounded by weights of its residue mod p.' },
  { name: 'two_thirds_p5', statement: 'theorem two_thirds_p5 (q r : ℕ) [Fact q.Prime] [Fact r.Prime] (h5q : 5 ≠ q) (hqr : q ≠ r) (h5r : 5 ≠ r) (n : ℕ) : 3 * |(cyclotomic (5 * q * r) ℤ).coeff n| ≤ 2 * 5',
    hint: 'Done by the house: bzdega with p = 5, then decide over the residues.' },
  { name: 'bzdega_closed', statement: 'theorem bzdega_closed (p M m g : ℕ) (hmM : m ≤ M) (hM : M < p) : ∑ x ∈ Finset.range p, bzU p M m g x ≤ min m (p - M) + (if M + m ≤ p then min (M + m) (p - M - m) else min (M + m - p) (2 * p - M - m)) ∧ ∑ x ∈ Finset.range p, bzL p M m g x ≤ min m (p - M) + min (M - m) (p - M + m)',
    hint: 'Count the residues in each of bzU\'s and bzL\'s conditions: each is an interval of residues, so its count is at most its length (Finset.card of a filter of Finset.range inside a Finset.Ico). Checked numerically for p ≤ 19, with equality for some g.' },
  { name: 'two_thirds_p7', statement: 'theorem two_thirds_p7 (q r : ℕ) [Fact q.Prime] [Fact r.Prime] (h7q : 7 ≠ q) (hqr : q ≠ r) (h7r : 7 ≠ r) (n : ℕ) : 3 * |(cyclotomic (7 * q * r) ℤ).coeff n| ≤ 2 * 7',
    hint: 'bzdega gives 4 except when q⁻¹ and r⁻¹ mod 7 are both in {2, 5} (there it gives 5): those cases need their own argument, for instance Kaplan\'s formula with q ≡ ±r mod 7. For p = 7 and q⁻¹ = r⁻¹ = 2 a coefficient 5 would need, among 7 consecutive integers k, two in the semigroup ⟨qr, 7r, 7q⟩ (residues a = 0, 1) and three with bzF = 2 (a = 4, 5, 6): rule that out. For general p the open cases are q⁻¹, r⁻¹ mod p both between p/6 and p/3 from 0 or from p.' },
  { name: 'ternary_neighbors', statement: 'theorem ternary_neighbors (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] (hpq : p < q) (hqr : q < r) (k : ℕ) : |(cyclotomic (p * q * r) ℤ).coeff (k + 1) - (cyclotomic (p * q * r) ℤ).coeff k| ≤ 1',
    hint: 'Gallot and Moree (2009): neighbouring ternary coefficients differ by at most one. Compare kaplan_formula at k + 1 and at k: the index sets shift by one (f (n + 1) ≡ f n + r⁻¹ mod pq), so most terms cancel in pairs; split it into small lemmas first.' },
  { name: 'two_thirds', statement: 'theorem two_thirds (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] (hpq : p < q) (hqr : q < r) (k : ℕ) : 3 * |(cyclotomic (p * q * r) ℤ).coeff k| ≤ 2 * p',
    hint: 'The goal (corrected Beiter conjecture). The claimed proof (arXiv 2304.09250) works in Kaplan\'s formula with the residues q* = q⁻¹ and r* = r⁻¹ mod p and splits into cases; by Kaplan\'s reduction only r mod pq matters. Break it into lemmas the café can check one at a time.' },
];

// the first step the library lacks
export function nextStep(names) {
  return STEPS.find(s => !names.includes(s.name)) || null;
}

// what is proved so far: the file's lemma part (after the header), and the names it declares
export function library() {
  const text = readFileSync(FILE, 'utf8');
  const body = text.split('-- The lemmas the café has proved, oldest first.')[1] || '';
  const names = [...body.matchAll(/^\s*(?:theorem|lemma|def|noncomputable def|abbrev)\s+([^\s:({\[]+)/gm)].map(m => m[1]);
  return { text, body: body.trim(), names };
}
