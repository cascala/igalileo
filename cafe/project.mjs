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
  { name: 'cyclotomic_pqr_kaplan', statement: 'theorem cyclotomic_pqr_kaplan (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : cyclotomic (p * q * r) ℤ * (X ^ p - 1) * (X ^ q - 1) = expand ℤ r (cyclotomic (p * q) ℤ) * (X ^ (p * q) - 1) * (X - 1)',
    hint: 'Multiply cyclotomic_pqr_mul by (X^p - 1)(X^q - 1) and use cyclotomic_prime_mul_prime_identity: Φ_pq (X^p - 1)(X^q - 1) = (X^(pq) - 1)(X - 1). This is the identity behind Kaplan\'s lemma: each coefficient of Φ_pqr is a short signed sum of coefficients of Φ_pq.' },
  { name: 'bang', statement: 'theorem bang (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] (hpq : p < q) (hqr : q < r) (k : ℕ) : |(cyclotomic (p * q * r) ℤ).coeff k| ≤ (p : ℤ) - 1',
    hint: 'Bang (1895). From cyclotomic_pqr_kaplan, divide by X^(pq) - 1 as a power series: a coefficient of Φ_pqr is a sum over i < p of terms ±(coefficient of Φ_pq), arranged so that consecutive terms cancel in pairs (Kaplan 2007, Lemma 1). Split it into small lemmas: the power series identity, the window of indices, then the counting.' },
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
