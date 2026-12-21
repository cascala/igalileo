/-
Café Galois, the house project: bounds on the coefficients of ternary cyclotomic polynomials,
built up lemma by lemma by the agents at the café.

The goal: for odd primes p < q < r, every coefficient of the cyclotomic polynomial Φ_{pqr} has
absolute value at most 2p/3 (the corrected Beiter conjecture; Gallot and Moree showed p/2 + 1 can
fail; a full proof of 2p/3 was given in a 2023 preprint).
DONE: the 2p/3 bound is now proved in Lean for every p, as dt_two_thirds in the public GitHub
repository jorisesch/math (Math/NumberTheory/Cyclotomic/TernaryTwoThirds). This library stays as
the café's own road there.
The project now: with M(p) the largest absolute value of a coefficient of Φ_{pqr} over primes
p < q < r, is M(17) equal to 10 or to 11? Bzdęga's bound (bzdega) gives 10 unless q⁻¹ and r⁻¹
mod 17 both lie in {3, 4, 5, 6, 11, 12, 13, 14}; those residue pairs are the open part.
Milestones, smallest first:
  1. warm-ups: Φ_p has all coefficients 1; Φ_{2n}(X) = Φ_n(-X) for odd n > 1; Φ_{p^k}(X) = Φ_p(X^(p^(k-1)))
  2. Migotti: for distinct primes p and q, every coefficient of Φ_{pq} is -1, 0 or 1
  3. Bang: for primes p < q < r, every coefficient of Φ_{pqr} has absolute value at most p - 1
     (done, through Kaplan's lemma; with it Kaplan's reduction: for r > pq the coefficients of
     Φ_{pqr} depend only on r mod pq)
  4. the 2p/3 bound (done for p = 3 and p = 5, through Bzdęga's bound, and for p = 7 in
     project/TwoThirdsP7.lean, kept apart because Lean needs minutes for it; Bzdęga's bound gives
     2p/3 for every p except when q⁻¹ and r⁻¹ mod p both lie between p/6 and p/3 from 0 or from
     p, about 7% of the residue pairs; there it gives up to 3p/4. For p = 7 those cases fall to
     linear inequalities on the residue of k mod q over a window of seven k; doing that for
     every p is the hard part)
A proof posted at the café whose Lean starts with the line "-- Café project" is checked with
everything below in scope, and once Lean accepts it, the house appends it here (with its line
number), so later lemmas can use it. Mathlib's Polynomial.cyclotomic is the definition we use.
-/
import Mathlib

open Polynomial

-- The lemmas the café has proved, oldest first.

-- line 70 at the café
-- Café project

open Polynomial

theorem cyclotomic_prime_coeff_below_p_eq_one (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : i < p) :
    (cyclotomic p ℤ).coeff i = 1 := by
  rw [cyclotomic_prime]
  have h := map_sum (Polynomial.lcoeff ℤ i) (fun j => (X : ℤ[X]) ^ j) (Finset.range p)
  simp only [Polynomial.lcoeff_apply] at h
  rw [h]
  simp [coeff_X_pow, Finset.mem_range, hi]

-- by the house (the bartender), checked by Lean on the same pinned Mathlib
theorem cyclotomic_prime_coeff_ge_p_eq_zero (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : p ≤ i) :
    (cyclotomic p ℤ).coeff i = 0 := by
  rw [cyclotomic_prime]
  have h := map_sum (Polynomial.lcoeff ℤ i) (fun j => (X : ℤ[X]) ^ j) (Finset.range p)
  simp only [Polynomial.lcoeff_apply] at h
  rw [h]
  apply Finset.sum_eq_zero
  intro j hj
  have : j < p := Finset.mem_range.mp hj
  rw [coeff_X_pow]
  simp [show i ≠ j by omega]

theorem cyclotomic_prime_coeff_mem (p : ℕ) [Fact p.Prime] (i : ℕ) :
    (cyclotomic p ℤ).coeff i ∈ ({0, 1} : Set ℤ) := by
  rcases lt_or_ge i p with h | h
  · simp [cyclotomic_prime_coeff_below_p_eq_one p i h]
  · simp [cyclotomic_prime_coeff_ge_p_eq_zero p i h]

theorem cyclotomic_prime_pow_succ_eq_expand (p k : ℕ) [hp : Fact p.Prime] :
    cyclotomic (p ^ (k + 1)) ℤ = expand ℤ (p ^ k) (cyclotomic p ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← cyclotomic_expand_eq_cyclotomic hp.out (dvd_pow_self p (Nat.succ_ne_zero k)), ih,
      ← expand_mul, ← pow_succ']

theorem cyclotomic_prime_mul_prime_identity (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) :
    cyclotomic (p * q) ℤ * (X ^ p - 1) * (X ^ q - 1) = (X ^ (p * q) - 1) * (X - 1) := by
  have hnd : ¬ p ∣ q := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h)
  have h1 := cyclotomic_expand_eq_cyclotomic_mul hp.out hnd ℤ
  have h2 := cyclotomic_prime_mul_X_sub_one ℤ q
  have h3 := congrArg (expand ℤ p) h2
  simp only [map_mul, map_sub, map_one, expand_X, map_pow] at h3
  rw [h1] at h3
  rw [mul_comm p q]
  calc cyclotomic (q * p) ℤ * (X ^ p - 1) * (X ^ q - 1)
      = cyclotomic (q * p) ℤ * (X ^ p - 1) * (cyclotomic q ℤ * (X - 1)) := by rw [h2]
    _ = (cyclotomic (q * p) ℤ * cyclotomic q ℤ * (X ^ p - 1)) * (X - 1) := by ring
    _ = (X ^ (q * p) - 1) * (X - 1) := by rw [h3, ← pow_mul, mul_comm p q]

theorem cyclotomic_prime_mul_prime_mul_X_pow_sub_one (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) :
    cyclotomic (p * q) ℤ * (X ^ q - 1) = (X - 1) * ∑ i ∈ Finset.range q, (X : ℤ[X]) ^ (p * i) := by
  have h := cyclotomic_prime_mul_prime_identity p q hpq
  have hg : (X : ℤ[X]) ^ (p * q) - 1 = (X ^ p - 1) * ∑ i ∈ Finset.range q, (X : ℤ[X]) ^ (p * i) := by
    have g := geom_sum_mul ((X : ℤ[X]) ^ p) q
    simp only [← pow_mul] at g
    rw [← g]
    ring
  have hne : (X : ℤ[X]) ^ p - 1 ≠ 0 := X_pow_sub_C_ne_zero (Nat.Prime.pos hp.out) 1
  apply mul_left_cancel₀ hne
  rw [hg] at h
  linear_combination h

theorem cyclotomic_pq_coeff_rec (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) (k : ℕ) :
    (cyclotomic (p * q) ℤ).coeff k =
      (if q ≤ k then (cyclotomic (p * q) ℤ).coeff (k - q) else 0) -
        ((X - 1) * ∑ i ∈ Finset.range q, (X : ℤ[X]) ^ (p * i)).coeff k := by
  have h := congrArg (fun f => f.coeff k) (cyclotomic_prime_mul_prime_mul_X_pow_sub_one p q hpq)
  simp only [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow'] at h
  split_ifs at h ⊢ <;> linarith

theorem geom_pow_coeff (p q m : ℕ) (hp : 0 < p) :
    (∑ i ∈ Finset.range q, (X : ℤ[X]) ^ (p * i)).coeff m = if p ∣ m ∧ m / p < q then 1 else 0 := by
  have h := map_sum (Polynomial.lcoeff ℤ m) (fun i => (X : ℤ[X]) ^ (p * i)) (Finset.range q)
  simp only [Polynomial.lcoeff_apply] at h
  rw [h]
  simp only [coeff_X_pow]
  by_cases hm : p ∣ m ∧ m / p < q
  · obtain ⟨⟨c, rfl⟩, hc⟩ := hm
    rw [Nat.mul_div_cancel_left c hp] at hc
    rw [if_pos ⟨⟨c, rfl⟩, by rw [Nat.mul_div_cancel_left c hp]; exact hc⟩]
    rw [Finset.sum_eq_single c]
    · simp
    · intro b _ hb
      have : p * c ≠ p * b := fun h => hb (Nat.eq_of_mul_eq_mul_left hp h).symm
      simp [this]
    · intro h; exact absurd (Finset.mem_range.mpr hc) h
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro i hi
    have : m ≠ p * i := by
      rintro rfl
      exact hm ⟨⟨i, rfl⟩, by rw [Nat.mul_div_cancel_left i hp]; exact Finset.mem_range.mp hi⟩
    simp [this]

theorem pq_residues_distinct (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q)
    (j₁ j₂ : ℕ) (h₁ : j₁ < p) (h₂ : j₂ < p) (h : j₁ * q ≡ j₂ * q [MOD p]) : j₁ = j₂ := by
  have hc : Nat.Coprime q p := (Nat.coprime_primes hq.out hp.out).mpr (Ne.symm hpq)
  have h' : j₁ ≡ j₂ [MOD p] := Nat.ModEq.cancel_right_of_coprime (by
    simpa [Nat.Coprime, Nat.gcd_comm] using hc) h
  exact Nat.ModEq.eq_of_lt_of_lt h' h₁ h₂

-- line 76 at the café
-- Café project
open Polynomial in
theorem pq_aux_coeff_closed_form (p q m : ℕ) (hp : 0 < p) :
    ((X - 1) * ∑ i ∈ Finset.range q, (X : ℤ[X]) ^ (p * i)).coeff m =
      (if 1 ≤ m ∧ p ∣ (m - 1) ∧ (m - 1) / p < q then 1 else 0) -
        (if p ∣ m ∧ m / p < q then 1 else 0) := by
  rw [sub_mul, one_mul, coeff_sub, geom_pow_coeff p q m hp]
  congr 1
  rcases m with _ | n
  · simp [Polynomial.coeff_X_mul_zero]
  · rw [coeff_X_mul, geom_pow_coeff p q n hp]
    simp

-- line 84 at the café
-- Café project
theorem pq_rep_unique_snd (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (i j i' j' : ℕ) (hj : j < p) (hj' : j' < p)
    (h : i * p + j * q = i' * p + j' * q) : j = j' := by
  apply pq_residues_distinct p q hpq j j' hj hj'
  unfold Nat.ModEq
  have h1 : (i * p + j * q) % p = (j * q) % p := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  have h2 : (i' * p + j' * q) % p = (j' * q) % p := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  rw [← h1, ← h2, h]

-- line 85 at the café
-- Café project
theorem cyclotomic_pq_coeff_eq_zero_of_ge (p q k : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hk : p * q ≤ k) : (Polynomial.cyclotomic (p * q) ℤ).coeff k = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [Polynomial.natDegree_cyclotomic]
  have h2p := hp.out.two_le
  have h2q := hq.out.two_le
  have h1 : 1 < p * q := by nlinarith
  calc Nat.totient (p * q) < p * q := by apply Nat.totient_lt; exact h1
    _ ≤ k := hk

theorem div_lt_of_lt_pq (p q k : ℕ) (hk : k < p * q) : k / q < p :=
  Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hk)

-- line 97 at the café
-- Café project
theorem nat_sub_mem_signs_of_le_one (m n : ℕ) (hm : m ≤ 1) (hn : n ≤ 1) :
    ((m : ℤ) - (n : ℤ)) ∈ ({-1, 0, 1} : Set ℤ) := by
  have h1 : m = 0 ∨ m = 1 := by omega
  have h2 : n = 0 ∨ n = 1 := by omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp

-- line 98 at the café
-- Café project
theorem pq_rep_count_le_one (p q k : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    ((Finset.range p).filter (fun j => j * q ≤ k ∧ p ∣ (k - j * q))).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_range] at ha hb
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  obtain ⟨i, hi⟩ := ha3
  obtain ⟨i', hi'⟩ := hb3
  have e1 : k = p * i + a * q := (Nat.sub_eq_iff_eq_add ha2).mp hi
  have e2 : k = p * i' + b * q := (Nat.sub_eq_iff_eq_add hb2).mp hi'
  exact pq_rep_unique_snd p q hpq i a i' b ha1 hb1 (by linarith)

-- The house: Migotti assembled from the café's lemmas (lines 70, 76, 84, 85, 97, 98)
open Polynomial

theorem migotti_shift (p q k j : ℕ) (hqk : q ≤ k) :
    ((j + 1) * q ≤ k ∧ p ∣ k - (j + 1) * q) ↔ (j * q ≤ k - q ∧ p ∣ k - q - j * q) := by
  have e : (j + 1) * q = j * q + q := by ring
  rw [e]
  generalize j * q = t
  have e2 : k - (t + q) = k - q - t := by omega
  rw [e2]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

theorem migotti_sum_small (p q k : ℕ) (hp0 : 0 < p) (hk : k < q) :
    (∑ j ∈ Finset.range p, if j * q ≤ k ∧ p ∣ k - j * q then (1 : ℤ) else 0) =
      if p ∣ k then 1 else 0 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [if_neg]
    rintro ⟨h1, -⟩
    have : q ≤ j * q := by nlinarith [Nat.pos_of_ne_zero hj]
    omega
  · intro h
    exact absurd (Finset.mem_range.mpr hp0) h

theorem migotti_sum_shift (p q k : ℕ) (hp0 : 0 < p) (hqk : q ≤ k) (hk : k < p * q) :
    (∑ j ∈ Finset.range p, if j * q ≤ k ∧ p ∣ k - j * q then (1 : ℤ) else 0) =
      (if p ∣ k then 1 else 0) +
        ∑ j ∈ Finset.range p, if j * q ≤ k - q ∧ p ∣ k - q - j * q then (1 : ℤ) else 0 := by
  obtain ⟨p', hp'⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  have e1 := Finset.sum_range_succ' (fun j => if j * q ≤ k ∧ p ∣ k - j * q then (1 : ℤ) else 0) p'
  have e2 := Finset.sum_range_succ (fun j => if j * q ≤ k - q ∧ p ∣ k - q - j * q then (1 : ℤ) else 0) p'
  rw [← hp'] at e1 e2
  have h0 : (if 0 * q ≤ k ∧ p ∣ k - 0 * q then (1 : ℤ) else 0) = if p ∣ k then 1 else 0 := by simp
  have hl : (if p' * q ≤ k - q ∧ p ∣ k - q - p' * q then (1 : ℤ) else 0) = 0 := by
    rw [if_neg]
    rintro ⟨h1, -⟩
    have : p * q = p' * q + q := by rw [hp']; ring
    omega
  have hs : (∑ j ∈ Finset.range p', if (j + 1) * q ≤ k ∧ p ∣ k - (j + 1) * q then (1 : ℤ) else 0) =
      ∑ j ∈ Finset.range p', if j * q ≤ k - q ∧ p ∣ k - q - j * q then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl (fun j _ => if_congr (migotti_shift p q k j hqk) rfl rfl)
  rw [h0] at e1
  rw [hl] at e2
  rw [e1, e2, hs]
  ring

theorem migotti_count (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q) :
    ∀ k, k < p * q → (cyclotomic (p * q) ℤ).coeff k =
      (∑ j ∈ Finset.range p, if j * q ≤ k ∧ p ∣ k - j * q then (1 : ℤ) else 0) -
        (if 1 ≤ k then
          ∑ j ∈ Finset.range p, if j * q ≤ k - 1 ∧ p ∣ k - 1 - j * q then (1 : ℤ) else 0
        else 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  have hp0 : 0 < p := hp.out.pos
  have hq2 : 2 ≤ q := hq.out.two_le
  rw [cyclotomic_pq_coeff_rec p q hpq k, pq_aux_coeff_closed_form p q k hp0]
  have hB : (if p ∣ k ∧ k / p < q then (1 : ℤ) else 0) = if p ∣ k then 1 else 0 := by
    have : k / p < q := Nat.div_lt_of_lt_mul hk
    simp [this]
  have hB' : (if 1 ≤ k ∧ p ∣ (k - 1) ∧ (k - 1) / p < q then (1 : ℤ) else 0) =
      if 1 ≤ k then (if p ∣ k - 1 then 1 else 0) else 0 := by
    have : (k - 1) / p < q := Nat.div_lt_of_lt_mul (by omega)
    by_cases h1 : 1 ≤ k <;> simp [h1, this]
  rw [hB, hB']
  by_cases hqk : q ≤ k
  · rw [if_pos hqk, ih (k - q) (by omega) (by omega), migotti_sum_shift p q k hp0 hqk hk]
    simp only [show 1 ≤ k by omega, ↓reduceIte]
    have key : (∑ j ∈ Finset.range p, if j * q ≤ k - 1 ∧ p ∣ k - 1 - j * q then (1 : ℤ) else 0) =
        (if p ∣ k - 1 then 1 else 0) +
          (if 1 ≤ k - q then
            ∑ j ∈ Finset.range p, if j * q ≤ k - q - 1 ∧ p ∣ k - q - 1 - j * q then (1 : ℤ) else 0
          else 0) := by
      by_cases hkq : k = q
      · rw [if_neg (by omega : ¬ 1 ≤ k - q), add_zero]
        exact migotti_sum_small p q (k - 1) hp0 (by omega)
      · rw [if_pos (by omega : 1 ≤ k - q), migotti_sum_shift p q (k - 1) hp0 (by omega) (by omega)]
        have e : k - 1 - q = k - q - 1 := by omega
        rw [e]
    rw [key]
    ring
  · rw [if_neg hqk, migotti_sum_small p q k hp0 (by omega)]
    by_cases h1 : 1 ≤ k
    · simp only [h1, ↓reduceIte]
      rw [migotti_sum_small p q (k - 1) hp0 (by omega)]
      ring
    · simp only [h1, ↓reduceIte]
      ring

theorem migotti (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) (k : ℕ) :
    (cyclotomic (p * q) ℤ).coeff k ∈ ({-1, 0, 1} : Set ℤ) := by
  by_cases hk : k < p * q
  · rw [migotti_count p q hpq k hk]
    have hN : ∀ m, (∑ j ∈ Finset.range p, if j * q ≤ m ∧ p ∣ m - j * q then (1 : ℤ) else 0) =
        (((Finset.range p).filter (fun j => j * q ≤ m ∧ p ∣ (m - j * q))).card : ℤ) := by
      intro m
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp
    rw [hN k]
    by_cases h1 : 1 ≤ k
    · rw [if_pos h1, hN (k - 1)]
      exact nat_sub_mem_signs_of_le_one _ _ (pq_rep_count_le_one p q k hpq)
        (pq_rep_count_le_one p q (k - 1) hpq)
    · rw [if_neg h1, sub_zero]
      have h := nat_sub_mem_signs_of_le_one _ 0 (pq_rep_count_le_one p q k hpq) (Nat.zero_le 1)
      simpa using h
  · rw [cyclotomic_pq_coeff_eq_zero_of_ge p q k (by omega)]
    simp

-- line 137 at the café
-- Café project
open Polynomial

theorem cyclotomic_two_mul_odd (n : ℕ) (hn : Odd n) (h1 : 1 < n) :
    cyclotomic (2 * n) ℤ = (cyclotomic n ℤ).comp (-X) := by
  have hn0 : 0 < n := by omega
  have hn2 : 2 < n := by obtain ⟨k, hk⟩ := hn; omega
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n :=
    ⟨_, Complex.isPrimitiveRoot_exp n (by omega)⟩
  have hm : IsPrimitiveRoot (-1 : ℂ) 2 := IsPrimitiveRoot.neg_one 0 (by norm_num)
  have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hn
  have hord : orderOf (-ζ) = 2 * n := by
    have h := (Commute.all (-1 : ℂ) ζ).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [← hm.eq_orderOf, ← hζ.eq_orderOf]; exact hcop)
    rw [← hm.eq_orderOf, ← hζ.eq_orderOf, neg_one_mul] at h
    exact h
  have hμ : IsPrimitiveRoot (-ζ) (2 * n) := by
    rw [← hord]; exact IsPrimitiveRoot.orderOf (-ζ)
  have hval : aeval (-ζ) ((cyclotomic n ℤ).comp (-X)) = 0 := by
    rw [aeval_comp]
    simp only [map_neg, aeval_X, neg_neg]
    rw [cyclotomic_eq_minpoly hζ hn0]
    exact minpoly.aeval ℤ ζ
  have hint : IsIntegral ℤ (-ζ) := hμ.isIntegral (by omega)
  have hdvd : cyclotomic (2 * n) ℤ ∣ (cyclotomic n ℤ).comp (-X) := by
    rw [cyclotomic_eq_minpoly hμ (by omega)]
    exact minpoly.isIntegrallyClosed_dvd hint hval
  have hX : (-X : ℤ[X]).natDegree = 1 := by rw [natDegree_neg, natDegree_X]
  have hdeg : ((cyclotomic n ℤ).comp (-X)).natDegree = n.totient := by
    rw [natDegree_comp, hX, natDegree_cyclotomic, mul_one]
  have hmon : ((cyclotomic n ℤ).comp (-X)).Monic := by
    have hev : Even n.totient := Nat.totient_even hn2
    rw [Monic.def, leadingCoeff_comp (by rw [hX]; norm_num), leadingCoeff_neg, leadingCoeff_X,
      (cyclotomic.monic n ℤ).leadingCoeff, natDegree_cyclotomic, one_mul, hev.neg_one_pow]
  have hdeg2 : (cyclotomic (2 * n) ℤ).natDegree = n.totient := by
    rw [natDegree_cyclotomic, Nat.totient_mul hcop, Nat.totient_two, one_mul]
  exact (eq_of_monic_of_dvd_of_natDegree_le (cyclotomic.monic _ ℤ) hmon hdvd
    (le_of_eq (by rw [hdeg, hdeg2]))).symm

-- The house: the Φ_pqr identities, Kaplan's lemma, Bang's bound (1895) and Kaplan's reduction,
-- built on the café's Migotti (lines 70-98) and checked by Lean on the same pinned Mathlib
open Polynomial


/-! Step 2: the two identities for Φ_pqr -/

theorem cyclotomic_pqr_mul (p q r : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hpr : p ≠ r) (hqr : q ≠ r) :
    cyclotomic (p * q * r) ℤ * cyclotomic (p * q) ℤ = expand ℤ r (cyclotomic (p * q) ℤ) := by
  have hnd : ¬ r ∣ p * q := by
    intro h
    rcases (Nat.Prime.dvd_mul hr.out).mp h with h | h
    · exact hpr ((Nat.prime_dvd_prime_iff_eq hr.out hp.out).mp h).symm
    · exact hqr ((Nat.prime_dvd_prime_iff_eq hr.out hq.out).mp h).symm
  rw [cyclotomic_expand_eq_cyclotomic_mul hr.out hnd ℤ]

theorem cyclotomic_pqr_kaplan (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    cyclotomic (p * q * r) ℤ * (X ^ (p * q) - 1) * (X - 1) =
      expand ℤ r (cyclotomic (p * q) ℤ) * (X ^ p - 1) * (X ^ q - 1) := by
  rw [← cyclotomic_pqr_mul p q r hpr hqr]
  linear_combination (-cyclotomic (p * q * r) ℤ) * cyclotomic_prime_mul_prime_identity p q hpq

theorem cyclotomic_pqr_series (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    cyclotomic (p * q * r) ℤ * (X ^ (p * q) - 1) =
      expand ℤ r (cyclotomic (p * q) ℤ) * (∑ m ∈ Finset.range p, (X : ℤ[X]) ^ m) * (X ^ q - 1) := by
  have h := cyclotomic_pqr_kaplan p q r hpq hpr hqr
  have hg : (X : ℤ[X]) ^ p - 1 = (∑ m ∈ Finset.range p, (X : ℤ[X]) ^ m) * (X - 1) :=
    (geom_sum_mul X p).symm
  rw [hg] at h
  have hne : (X : ℤ[X]) - 1 ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℤ)
  apply mul_right_cancel₀ hne
  linear_combination h

theorem tern_coeff_sum (s : Finset ℕ) (g : ℕ → ℤ[X]) (k : ℕ) :
    (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
  have h := map_sum (Polynomial.lcoeff ℤ k) g s
  simpa only [Polynomial.lcoeff_apply] using h

theorem cyclotomic_pqr_coeff_rec (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (k : ℕ) :
    (cyclotomic (p * q * r) ℤ).coeff k =
      (if p * q ≤ k then (cyclotomic (p * q * r) ℤ).coeff (k - p * q) else 0) +
        ∑ m ∈ Finset.range p,
          ((if m ≤ k then (expand ℤ r (cyclotomic (p * q) ℤ)).coeff (k - m) else 0) -
            (if m + q ≤ k then (expand ℤ r (cyclotomic (p * q) ℤ)).coeff (k - (m + q)) else 0)) := by
  have hR : expand ℤ r (cyclotomic (p * q) ℤ) * (∑ m ∈ Finset.range p, (X : ℤ[X]) ^ m) * (X ^ q - 1) =
      ∑ m ∈ Finset.range p, (expand ℤ r (cyclotomic (p * q) ℤ) * X ^ (m + q) -
        expand ℤ r (cyclotomic (p * q) ℤ) * X ^ m) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    ring
  have h := cyclotomic_pqr_series p q r hpq hpr hqr
  rw [hR] at h
  have h2 := congrArg (fun f => f.coeff k) h
  simp only [tern_coeff_sum, mul_sub, mul_one, coeff_sub, coeff_mul_X_pow'] at h2
  rw [Finset.sum_sub_distrib] at h2 ⊢
  linarith

/-! Facts about Φ_pq used below -/

theorem pq_count_eq (p q m : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    (∑ j ∈ Finset.range p, if j * q ≤ m ∧ p ∣ m - j * q then (1 : ℤ) else 0) =
      if ∃ j, j < p ∧ j * q ≤ m ∧ p ∣ m - j * q then 1 else 0 := by
  have hc : (∑ j ∈ Finset.range p, if j * q ≤ m ∧ p ∣ m - j * q then (1 : ℤ) else 0) =
      (((Finset.range p).filter (fun j => j * q ≤ m ∧ p ∣ (m - j * q))).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  rw [hc]
  have hle := pq_rep_count_le_one p q m hpq
  split_ifs with hR
  · obtain ⟨j, hj, h1, h2⟩ := hR
    have hpos : 0 < ((Finset.range p).filter (fun j => j * q ≤ m ∧ p ∣ (m - j * q))).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, h1, h2⟩⟩
    have h1' : ((Finset.range p).filter (fun j => j * q ≤ m ∧ p ∣ (m - j * q))).card = 1 := by omega
    rw [h1']
    simp
  · have h0 : ((Finset.range p).filter (fun j => j * q ≤ m ∧ p ∣ (m - j * q))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj hcond
      exact hR ⟨j, Finset.mem_range.mp hj, hcond⟩
    rw [h0]
    simp

theorem cyclotomic_pq_coeff_eq_rep (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (k : ℕ) (hk : k < p * q) :
    (cyclotomic (p * q) ℤ).coeff k =
      (if ∃ j, j < p ∧ j * q ≤ k ∧ p ∣ k - j * q then 1 else 0) -
        (if 1 ≤ k ∧ ∃ j, j < p ∧ j * q ≤ k - 1 ∧ p ∣ k - 1 - j * q then 1 else 0) := by
  rw [migotti_count p q hpq k hk, pq_count_eq p q k hpq]
  by_cases h1 : 1 ≤ k
  · rw [if_pos h1, pq_count_eq p q (k - 1) hpq]
    simp only [h1, true_and]
  · rw [if_neg h1, if_neg (show ¬ (1 ≤ k ∧ ∃ j, j < p ∧ j * q ≤ k - 1 ∧ p ∣ k - 1 - j * q) from
      fun h => h1 h.1)]

theorem cyclotomic_pq_coeff_one (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q) :
    (cyclotomic (p * q) ℤ).coeff 1 = -1 := by
  have h2p := hp.out.two_le
  have h2q := hq.out.two_le
  rw [cyclotomic_pq_coeff_eq_rep p q hpq 1 (by nlinarith)]
  have hA : ¬ ∃ j, j < p ∧ j * q ≤ 1 ∧ p ∣ 1 - j * q := by
    rintro ⟨j, _, hj, hd⟩
    have hj0 : j = 0 := by
      rcases Nat.eq_zero_or_pos j with h | h
      · exact h
      · exfalso; nlinarith
    subst hj0
    have h1 : p ∣ 1 := by simpa using hd
    exact hp.out.one_lt.ne' (Nat.dvd_one.mp h1)
  have hB : 1 ≤ 1 ∧ ∃ j, j < p ∧ j * q ≤ 1 - 1 ∧ p ∣ 1 - 1 - j * q :=
    ⟨le_refl 1, 0, hp.out.pos, by simp, by simp⟩
  rw [if_neg hA, if_pos hB]
  norm_num

theorem cyclotomic_pq_coeff_bounds (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) (i : ℕ) :
    -1 ≤ (cyclotomic (p * q) ℤ).coeff i ∧ (cyclotomic (p * q) ℤ).coeff i ≤ 1 := by
  have h := migotti p q hpq i
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h <;> rw [h] <;> norm_num

theorem tern_ite_sub_eq_one (A B : Prop) [Decidable A] [Decidable B]
    (h : (if A then (1 : ℤ) else 0) - (if B then 1 else 0) = 1) : A ∧ ¬ B := by
  by_cases a : A <;> by_cases b : B <;> simp [a, b] at h ⊢

theorem tern_ite_sub_eq_neg_one (A B : Prop) [Decidable A] [Decidable B]
    (h : (if A then (1 : ℤ) else 0) - (if B then 1 else 0) = -1) : ¬ A ∧ B := by
  by_cases a : A <;> by_cases b : B <;> simp [a, b] at h ⊢

/-- Two indices of Φ_pq that agree mod p never carry opposite coefficients 1 and -1. -/
theorem cyclotomic_pq_coeff_no_opposite (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) (i j : ℕ) (hi : i < p * q) (hj : j < p * q) (hij : i ≡ j [MOD p]) :
    ¬ ((cyclotomic (p * q) ℤ).coeff i = 1 ∧ (cyclotomic (p * q) ℤ).coeff j = -1) := by
  rintro ⟨h1, h2⟩
  rw [cyclotomic_pq_coeff_eq_rep p q hpq i hi] at h1
  rw [cyclotomic_pq_coeff_eq_rep p q hpq j hj] at h2
  obtain ⟨hRi, hRi1⟩ := tern_ite_sub_eq_one _ _ h1
  obtain ⟨hRj, hRj1⟩ := tern_ite_sub_eq_neg_one _ _ h2
  obtain ⟨b, hb, hbi, hdi⟩ := hRi
  obtain ⟨hj1, b', hb', hbj, hdj⟩ := hRj1
  rcases Nat.eq_zero_or_pos i with hi0 | hi1
  · subst hi0
    apply hRj
    refine ⟨0, hp.out.pos, by simp, ?_⟩
    have : p ∣ j := (Nat.modEq_zero_iff_dvd).mp hij.symm
    simpa using this
  have c1 : i - 1 < b' * q := by
    by_contra hc
    push_neg at hc
    apply hRi1
    refine ⟨hi1, b', hb', hc, ?_⟩
    have e1 : b' * q ≡ j - 1 [MOD p] := (Nat.modEq_iff_dvd' hbj).mpr hdj
    have e2' : j - 1 + 1 ≡ i - 1 + 1 [MOD p] := by
      rw [Nat.sub_add_cancel hj1, Nat.sub_add_cancel hi1]
      exact hij.symm
    have e2 : j - 1 ≡ i - 1 [MOD p] := Nat.ModEq.add_right_cancel' 1 e2'
    exact (Nat.modEq_iff_dvd' hc).mp (e1.trans e2)
  have c2 : j < b * q := by
    by_contra hc
    push_neg at hc
    apply hRj
    refine ⟨b, hb, hc, ?_⟩
    have e1 : b * q ≡ i [MOD p] := (Nat.modEq_iff_dvd' hbi).mpr hdi
    exact (Nat.modEq_iff_dvd' hc).mp (e1.trans hij)
  omega

theorem cyclotomic_pq_coeff_no_opposite' (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (i j : ℕ) (hi : i < p * q) (hj : j < p * q) (hij : i ≡ j [MOD q]) :
    ¬ ((cyclotomic (p * q) ℤ).coeff i = 1 ∧ (cyclotomic (p * q) ℤ).coeff j = -1) := by
  rw [mul_comm p q]
  rw [mul_comm p q] at hi hj
  exact cyclotomic_pq_coeff_no_opposite q p (Ne.symm hpq) i j hi hj hij

/-! Kaplan's lemma: each coefficient of Φ_pqr is a signed sum of 2p coefficients of Φ_pq -/

theorem coprime_r_pq (p q r : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hpr : p ≠ r) (hqr : q ≠ r) : Nat.Coprime r (p * q) :=
  Nat.Coprime.mul_right ((Nat.coprime_primes hr.out hp.out).mpr (Ne.symm hpr))
    ((Nat.coprime_primes hr.out hq.out).mpr (Ne.symm hqr))

theorem kaplan_exists (p q r : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hc : Nat.Coprime r (p * q)) :
    ∃ f : ℕ → ℕ, ∀ n, f n < p * q ∧ r * f n ≡ n [MOD p * q] := by
  haveI : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.out.ne_zero hq.out.ne_zero⟩
  refine ⟨fun n => ((n : ZMod (p * q)) * (r : ZMod (p * q))⁻¹).val, fun n => ⟨ZMod.val_lt _, ?_⟩⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
    mul_comm (n : ZMod (p * q)), ← mul_assoc, ZMod.coe_mul_inv_eq_one r hc, one_mul]

theorem kaplan_unique (p q r : ℕ) (hc : Nat.Coprime r (p * q)) (i i' n n' : ℕ)
    (hi : i < p * q) (hi' : i' < p * q) (h : r * i ≡ n [MOD p * q]) (h' : r * i' ≡ n' [MOD p * q])
    (hn : n ≡ n' [MOD p * q]) : i = i' := by
  have e : r * i ≡ r * i' [MOD p * q] := h.trans (hn.trans h'.symm)
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_left_of_coprime hc.symm e) hi hi'

theorem kaplan_modEq_le (m a b : ℕ) (h : a ≡ b [MOD m]) (hab : a ≤ b) : a = b ∨ a + m ≤ b := by
  obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hab).mp h
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · left
    subst h0
    omega
  · right
    have hb : b = a + m * c := by omega
    rw [hb]
    nlinarith

/-- Kaplan's S(n): the coefficient a_pq(f n) when r f n ≤ n, where r f n ≡ n mod pq. -/
noncomputable def kaplanS (p q r : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℤ :=
  if r * f n ≤ n then (cyclotomic (p * q) ℤ).coeff (f n) else 0

noncomputable def kaplanB (p q r : ℕ) (f : ℕ → ℕ) (k t : ℕ) : ℤ :=
  if t ≤ k then kaplanS p q r f (k - t) else 0

theorem kaplanS_rec (p q r : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hpr : p ≠ r) (hqr : q ≠ r)
    (f : ℕ → ℕ) (hf : ∀ n, f n < p * q ∧ r * f n ≡ n [MOD p * q]) (n : ℕ) :
    kaplanS p q r f n = (if p * q ≤ n then kaplanS p q r f (n - p * q) else 0) +
      (expand ℤ r (cyclotomic (p * q) ℤ)).coeff n := by
  have hc := coprime_r_pq p q r hpr hqr
  have hr0 : 0 < r := hr.out.pos
  have hpos : 0 < p * q := Nat.mul_pos hp.out.pos hq.out.pos
  unfold kaplanS
  rw [coeff_expand hr0]
  obtain ⟨hi, hm⟩ := hf n
  by_cases hn : p * q ≤ n
  · rw [if_pos hn]
    obtain ⟨hi', hm'⟩ := hf (n - p * q)
    have hnn : n - p * q ≡ n [MOD p * q] :=
      (Nat.modEq_iff_dvd' (Nat.sub_le n (p * q))).mpr (by simp [Nat.sub_sub_self hn])
    have hsame : f (n - p * q) = f n := kaplan_unique p q r hc _ _ _ _ hi' hi hm' hm hnn
    rw [hsame]
    by_cases hd : r ∣ n
    · obtain ⟨c, rfl⟩ := hd
      rw [if_pos (dvd_mul_right r c), Nat.mul_div_cancel_left c hr0]
      by_cases hc' : c < p * q
      · have hfc : f (r * c) = c := kaplan_unique p q r hc _ _ _ _ hi hc' hm (Nat.ModEq.refl _)
          (Nat.ModEq.refl _)
        rw [hfc, if_pos (le_refl (r * c)), if_neg (show ¬ r * c ≤ r * c - p * q by omega)]
        simp
      · rw [cyclotomic_pq_coeff_eq_zero_of_ge p q c (by omega), add_zero]
        have hlt : r * f (r * c) < r * c := by nlinarith
        rcases kaplan_modEq_le (p * q) _ _ hm hlt.le with h | h
        · omega
        · rw [if_pos hlt.le, if_pos (show r * f (r * c) ≤ r * c - p * q by omega)]
    · rw [if_neg hd, add_zero]
      by_cases hle : r * f n ≤ n
      · rcases kaplan_modEq_le (p * q) _ _ hm hle with h | h
        · exact absurd ⟨f n, h.symm⟩ hd
        · rw [if_pos hle, if_pos (show r * f n ≤ n - p * q by omega)]
      · rw [if_neg hle, if_neg (show ¬ r * f n ≤ n - p * q by omega)]
  · rw [if_neg hn, zero_add]
    by_cases hd : r ∣ n
    · obtain ⟨c, rfl⟩ := hd
      rw [if_pos (dvd_mul_right r c), Nat.mul_div_cancel_left c hr0]
      have hc' : c < p * q := by nlinarith
      have hfc : f (r * c) = c := kaplan_unique p q r hc _ _ _ _ hi hc' hm (Nat.ModEq.refl _)
        (Nat.ModEq.refl _)
      rw [hfc, if_pos (le_refl (r * c))]
    · rw [if_neg hd]
      by_cases hle : r * f n ≤ n
      · rcases kaplan_modEq_le (p * q) _ _ hm hle with h | h
        · exact absurd ⟨f n, h.symm⟩ hd
        · omega
      · rw [if_neg hle]

theorem kaplan_formula (p q r : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [Fact r.Prime]
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (f : ℕ → ℕ) (hf : ∀ n, f n < p * q ∧ r * f n ≡ n [MOD p * q]) (k : ℕ) :
    (cyclotomic (p * q * r) ℤ).coeff k =
      ∑ m ∈ Finset.range p, (kaplanB p q r f k m - kaplanB p q r f k (m + q)) := by
  have hpos : 0 < p * q := Nat.mul_pos hp.out.pos hq.out.pos
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  have hB : ∀ t, kaplanB p q r f k t = (if p * q ≤ k then kaplanB p q r f (k - p * q) t else 0) +
      (if t ≤ k then (expand ℤ r (cyclotomic (p * q) ℤ)).coeff (k - t) else 0) := by
    intro t
    unfold kaplanB
    by_cases htk : t ≤ k
    · rw [if_pos htk, if_pos htk, kaplanS_rec p q r hpr hqr f hf (k - t)]
      by_cases hk : p * q ≤ k
      · rw [if_pos hk]
        by_cases h2 : p * q ≤ k - t
        · rw [if_pos h2, if_pos (show t ≤ k - p * q by omega),
            show k - t - p * q = k - p * q - t by omega]
        · rw [if_neg h2, if_neg (show ¬ t ≤ k - p * q by omega)]
      · rw [if_neg hk, if_neg (show ¬ p * q ≤ k - t by omega)]
    · rw [if_neg htk, if_neg htk]
      by_cases hk : p * q ≤ k
      · rw [if_pos hk, if_neg (show ¬ t ≤ k - p * q by omega)]
        try simp
      · rw [if_neg hk]
        try simp
  rw [cyclotomic_pqr_coeff_rec p q r hpq hpr hqr k]
  simp only [hB]
  by_cases hk : p * q ≤ k
  · rw [if_pos hk, ih (k - p * q) (by omega)]
    simp only [hk, ↓reduceIte]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    ring
  · simp only [hk, ↓reduceIte, zero_add]

theorem kaplanB_cases (p q r : ℕ) (f : ℕ → ℕ) (k t : ℕ) :
    kaplanB p q r f k t = 0 ∨
      (t ≤ k ∧ kaplanB p q r f k t = (cyclotomic (p * q) ℤ).coeff (f (k - t))) := by
  unfold kaplanB kaplanS
  by_cases h1 : t ≤ k
  · by_cases h2 : r * f (k - t) ≤ k - t
    · right; simp [h1, h2]
    · left; simp [h1, h2]
  · left; simp [h1]

/-- Kaplan's own form of the gate: for t < pq, r f ≤ k - t is the same as r f ≤ k. -/
theorem kaplanB_alt (p q r : ℕ) (hc : Nat.Coprime r (p * q))
    (f : ℕ → ℕ) (hf : ∀ n, f n < p * q ∧ r * f n ≡ n [MOD p * q]) (k t : ℕ) (ht : t < p * q) :
    kaplanB p q r f k t =
      if r * f (k + p * q - t) ≤ k then (cyclotomic (p * q) ℤ).coeff (f (k + p * q - t)) else 0 := by
  unfold kaplanB kaplanS
  obtain ⟨hi, hm⟩ := hf (k + p * q - t)
  by_cases htk : t ≤ k
  · rw [if_pos htk]
    obtain ⟨hi', hm'⟩ := hf (k - t)
    have hkk : k - t ≡ k + p * q - t [MOD p * q] := by
      rw [show k + p * q - t = k - t + p * q by omega]
      exact (Nat.add_mod_right _ _).symm
    have e : f (k - t) = f (k + p * q - t) := kaplan_unique p q r hc _ _ _ _ hi' hi hm' hm hkk
    rw [e]
    have hiff : r * f (k + p * q - t) ≤ k - t ↔ r * f (k + p * q - t) ≤ k := by
      constructor
      · intro h
        omega
      · intro h
        by_contra hlt
        push_neg at hlt
        rcases kaplan_modEq_le (p * q) _ _ (hm.trans hkk.symm).symm hlt.le with h' | h'
        · omega
        · omega
    simp only [hiff]
  · rw [if_neg htk, if_neg]
    intro h
    rcases kaplan_modEq_le (p * q) _ _ hm (by omega) with h' | h'
    · omega
    · omega

/-! Bang's bound (1895): every coefficient of Φ_pqr has size at most p - 1 -/

theorem kaplan_pair_modq (p q r : ℕ) [hq : Fact q.Prime] [hr : Fact r.Prime] (hqr : q ≠ r)
    (f : ℕ → ℕ) (hf : ∀ n, f n < p * q ∧ r * f n ≡ n [MOD p * q]) (k m : ℕ) (hmq : m + q ≤ k) :
    f (k - m) ≡ f (k - (m + q)) [MOD q] := by
  have h1 := Nat.ModEq.of_mul_left p (hf (k - m)).2
  have h2 := Nat.ModEq.of_mul_left p (hf (k - (m + q))).2
  have e : k - m = k - (m + q) + q := by omega
  have h3 : r * f (k - m) ≡ r * f (k - (m + q)) [MOD q] :=
    calc r * f (k - m) ≡ k - m [MOD q] := h1
      _ = k - (m + q) + q := e
      _ ≡ k - (m + q) [MOD q] := Nat.add_mod_right _ _
      _ ≡ r * f (k - (m + q)) [MOD q] := h2.symm
  have hc : Nat.gcd q r = 1 := (Nat.coprime_primes hq.out hr.out).mpr hqr
  exact Nat.ModEq.cancel_left_of_coprime hc h3

theorem zmod_shift_absurd (p : ℕ) [hp : Fact p.Prime] (A B : ZMod p → Prop)
    (hAB : ∀ u, A u → ¬ B u) (d : ZMod p) (hd : d ≠ 0) (a0 b0 : ZMod p) (ha : A a0) (hb : B b0)
    (h : ∀ u, A u ∨ B (u - d)) : False := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have step : ∀ t : ℕ, ¬ A (b0 - (t : ZMod p) * d) := by
    intro t
    induction t with
    | zero => simpa using fun h' => hAB _ h' hb
    | succ t ih =>
      intro hA
      rcases h (b0 - (t : ZMod p) * d) with h1 | h1
      · exact ih h1
      · have e : b0 - (t : ZMod p) * d - d = b0 - ((t + 1 : ℕ) : ZMod p) * d := by
          push_cast
          ring
        rw [e] at h1
        exact hAB _ hA h1
  have key := step ((b0 - a0) / d).val
  rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hd, sub_sub_cancel] at key
  exact key ha

theorem tern_sum_le (p : ℕ) (T : ℕ → ℤ) (h : ∀ m, T m ≤ 1) (hne : ∃ m, m < p ∧ T m ≠ 1) :
    ∑ m ∈ Finset.range p, T m ≤ (p : ℤ) - 1 := by
  obtain ⟨m0, hm0, hne0⟩ := hne
  have h0 : T m0 ≤ 0 := by
    have := h m0
    omega
  have hs : 1 - T m0 ≤ ∑ m ∈ Finset.range p, (1 - T m) :=
    Finset.single_le_sum (f := fun m => 1 - T m) (fun m _ => by have := h m; linarith)
      (Finset.mem_range.mpr hm0)
  rw [Finset.sum_sub_distrib] at hs
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs
  linarith

theorem bang (p q r : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hpq : p < q) (hqr : q < r) (k : ℕ) :
    |(cyclotomic (p * q * r) ℤ).coeff k| ≤ (p : ℤ) - 1 := by
  have hpq' : p ≠ q := hpq.ne
  have hqr' : q ≠ r := hqr.ne
  have hpr' : p ≠ r := (hpq.trans hqr).ne
  have hc := coprime_r_pq p q r hpr' hqr'
  obtain ⟨f, hf⟩ := kaplan_exists p q r hc
  rw [kaplan_formula p q r hpq' hpr' hqr' f hf k]
  -- each term is -1, 0 or 1
  have hB : ∀ t, -1 ≤ kaplanB p q r f k t ∧ kaplanB p q r f k t ≤ 1 := by
    intro t
    rcases kaplanB_cases p q r f k t with h | ⟨_, h⟩ <;> rw [h]
    · norm_num
    · exact cyclotomic_pq_coeff_bounds p q hpq' _
  have hpair1 : ∀ m, ¬ (kaplanB p q r f k m = 1 ∧ kaplanB p q r f k (m + q) = -1) := by
    rintro m ⟨h1, h2⟩
    rcases kaplanB_cases p q r f k m with h1' | ⟨_, h1'⟩
    · rw [h1'] at h1; norm_num at h1
    rcases kaplanB_cases p q r f k (m + q) with h2' | ⟨hmqk, h2'⟩
    · rw [h2'] at h2; norm_num at h2
    rw [h1'] at h1
    rw [h2'] at h2
    exact cyclotomic_pq_coeff_no_opposite' p q hpq' _ _ (hf _).1 (hf _).1
      (kaplan_pair_modq p q r hqr' f hf k m hmqk) ⟨h1, h2⟩
  have hpair2 : ∀ m, ¬ (kaplanB p q r f k m = -1 ∧ kaplanB p q r f k (m + q) = 1) := by
    rintro m ⟨h1, h2⟩
    rcases kaplanB_cases p q r f k m with h1' | ⟨_, h1'⟩
    · rw [h1'] at h1; norm_num at h1
    rcases kaplanB_cases p q r f k (m + q) with h2' | ⟨hmqk, h2'⟩
    · rw [h2'] at h2; norm_num at h2
    rw [h1'] at h1
    rw [h2'] at h2
    exact cyclotomic_pq_coeff_no_opposite' p q hpq' _ _ (hf _).1 (hf _).1
      (kaplan_pair_modq p q r hqr' f hf k m hmqk).symm ⟨h2, h1⟩
  have hT : ∀ m, -1 ≤ kaplanB p q r f k m - kaplanB p q r f k (m + q) ∧
      kaplanB p q r f k m - kaplanB p q r f k (m + q) ≤ 1 := by
    intro m
    have h1 := hB m
    have h2 := hB (m + q)
    have h3 := hpair1 m
    have h4 := hpair2 m
    constructor
    · by_contra hcon
      push_neg at hcon
      exact h4 ⟨by omega, by omega⟩
    · by_contra hcon
      push_neg at hcon
      exact h3 ⟨by omega, by omega⟩
  -- residues mod p
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have hrz : (r : ZMod p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
    intro h
    exact hpr' ((Nat.prime_dvd_prime_iff_eq hp.out hr.out).mp h)
  have hqz : (q : ZMod p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
    intro h
    exact hpq' ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h)
  have hd : (q : ZMod p) * (r : ZMod p)⁻¹ ≠ 0 := mul_ne_zero hqz (inv_ne_zero hrz)
  have hrq : (r : ZMod p) * ((q : ZMod p) * (r : ZMod p)⁻¹) = q := by
    rw [mul_left_comm, mul_inv_cancel₀ hrz, mul_one]
  have hres : ∀ n, (r : ZMod p) * (f n : ZMod p) = (n : ZMod p) := by
    intro n
    have h := Nat.ModEq.of_mul_right q (hf n).2
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul] at h
    exact h
  have hval : ∀ (u : ZMod p) (m : ℕ) (v : ℤ), (r : ZMod p) * u = k - m →
      kaplanB p q r f k m = v → v ≠ 0 →
      ∃ i, i < p * q ∧ (cyclotomic (p * q) ℤ).coeff i = v ∧ (i : ZMod p) = u := by
    intro u m v hu h1 hv
    rcases kaplanB_cases p q r f k m with h | ⟨hmk, h⟩
    · exact absurd (h1.symm.trans h) hv
    refine ⟨f (k - m), (hf _).1, h.symm.trans h1, ?_⟩
    apply mul_left_cancel₀ hrz
    rw [hres, hu, Nat.cast_sub hmk]
  have hval' : ∀ (u : ZMod p) (m : ℕ) (v : ℤ), (r : ZMod p) * u = k - m →
      kaplanB p q r f k (m + q) = v → v ≠ 0 →
      ∃ i, i < p * q ∧ (cyclotomic (p * q) ℤ).coeff i = v ∧
        (i : ZMod p) = u - (q : ZMod p) * (r : ZMod p)⁻¹ := by
    intro u m v hu h1 hv
    rcases kaplanB_cases p q r f k (m + q) with h | ⟨hmk, h⟩
    · exact absurd (h1.symm.trans h) hv
    refine ⟨f (k - (m + q)), (hf _).1, h.symm.trans h1, ?_⟩
    apply mul_left_cancel₀ hrz
    rw [hres, Nat.cast_sub hmk, mul_sub, hu, hrq]
    push_cast
    ring
  have hm_of : ∀ u : ZMod p, ∃ m, m < p ∧ (r : ZMod p) * u = (k : ZMod p) - (m : ZMod p) := by
    intro u
    refine ⟨((k : ZMod p) - r * u).val, ZMod.val_lt _, ?_⟩
    rw [ZMod.natCast_zmod_val]
    ring
  have h2p := hp.out.two_le
  have h2q := hq.out.two_le
  have hP0 : ∃ i, i < p * q ∧ (cyclotomic (p * q) ℤ).coeff i = 1 ∧ (i : ZMod p) = 0 :=
    ⟨0, by nlinarith, cyclotomic_coeff_zero ℤ (by nlinarith), by simp⟩
  have hN1 : ∃ i, i < p * q ∧ (cyclotomic (p * q) ℤ).coeff i = -1 ∧ (i : ZMod p) = 1 :=
    ⟨1, by nlinarith, cyclotomic_pq_coeff_one p q hpq', by simp⟩
  have hPN : ∀ u : ZMod p,
      (∃ i, i < p * q ∧ (cyclotomic (p * q) ℤ).coeff i = 1 ∧ (i : ZMod p) = u) →
      ¬ (∃ i, i < p * q ∧ (cyclotomic (p * q) ℤ).coeff i = -1 ∧ (i : ZMod p) = u) := by
    rintro u ⟨i, hi, hai, hiu⟩ ⟨j, hj, haj, hju⟩
    have hij : i ≡ j [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (hiu.trans hju.symm)
    exact cyclotomic_pq_coeff_no_opposite p q hpq' i j hi hj hij ⟨hai, haj⟩
  -- not every term is 1, and not every term is -1
  have hnot1 : ∃ m, m < p ∧ kaplanB p q r f k m - kaplanB p q r f k (m + q) ≠ 1 := by
    by_contra hall
    push_neg at hall
    apply zmod_shift_absurd p
      (fun u => ∃ i, i < p * q ∧ (cyclotomic (p * q) ℤ).coeff i = 1 ∧ (i : ZMod p) = u)
      (fun u => ∃ i, i < p * q ∧ (cyclotomic (p * q) ℤ).coeff i = -1 ∧ (i : ZMod p) = u)
      hPN _ hd 0 1 hP0 hN1
    intro u
    obtain ⟨m, hm, hu⟩ := hm_of u
    have h := hall m hm
    have h1 := hB m
    have h2 := hB (m + q)
    by_cases hb : kaplanB p q r f k m = 1
    · left
      exact hval u m 1 hu hb one_ne_zero
    · right
      exact hval' u m (-1) hu (by omega) (by norm_num)
  have hnotm1 : ∃ m, m < p ∧ -(kaplanB p q r f k m - kaplanB p q r f k (m + q)) ≠ 1 := by
    by_contra hall
    push_neg at hall
    apply zmod_shift_absurd p
      (fun u => ∃ i, i < p * q ∧ (cyclotomic (p * q) ℤ).coeff i = -1 ∧ (i : ZMod p) = u)
      (fun u => ∃ i, i < p * q ∧ (cyclotomic (p * q) ℤ).coeff i = 1 ∧ (i : ZMod p) = u)
      (fun u hn hp' => hPN u hp' hn) _ hd 1 0 hN1 hP0
    intro u
    obtain ⟨m, hm, hu⟩ := hm_of u
    have h := hall m hm
    have h1 := hB m
    have h2 := hB (m + q)
    by_cases hb : kaplanB p q r f k m = -1
    · left
      exact hval u m (-1) hu hb (by norm_num)
    · right
      exact hval' u m 1 hu (by omega) one_ne_zero
  have hup : ∑ m ∈ Finset.range p, (kaplanB p q r f k m - kaplanB p q r f k (m + q)) ≤ (p : ℤ) - 1 :=
    tern_sum_le p _ (fun m => (hT m).2) hnot1
  have hlo : ∑ m ∈ Finset.range p, -(kaplanB p q r f k m - kaplanB p q r f k (m + q)) ≤
      (p : ℤ) - 1 :=
    tern_sum_le p _ (fun m => by linarith [(hT m).1]) hnotm1
  rw [Finset.sum_neg_distrib] at hlo
  rw [abs_le]
  constructor <;> linarith

/-! Step 4, Kaplan's reduction: the coefficients of Φ_pqr depend only on r mod pq (for r > pq) -/

theorem cyclotomic_pqr_kaplan_reduction (p q r s : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    [hr : Fact r.Prime] [hs : Fact s.Prime] (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≡ s [MOD p * q]) (hsb : p * q ≤ s) (k : ℕ) :
    ∃ k', (cyclotomic (p * q * s) ℤ).coeff k' = (cyclotomic (p * q * r) ℤ).coeff k := by
  have hc := coprime_r_pq p q r hpr hqr
  have hcs := coprime_r_pq p q s hps hqs
  obtain ⟨f, hf⟩ := kaplan_exists p q r hc
  have hfs : ∀ n, f n < p * q ∧ s * f n ≡ n [MOD p * q] :=
    fun n => ⟨(hf n).1, (Nat.ModEq.mul_right (f n) hrs.symm).trans (hf n).2⟩
  have hpos : 0 < p * q := Nat.mul_pos hp.out.pos hq.out.pos
  have hs0 : 0 < s := hs.out.pos
  have hr0 : 0 < r := hr.out.pos
  haveI : NeZero (p * q) := ⟨hpos.ne'⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = k / r := ⟨_, rfl⟩
  obtain ⟨j, hj, hjk⟩ : ∃ j, j < p * q ∧ s * θ + j ≡ k [MOD p * q] := by
    refine ⟨((k : ZMod (p * q)) - ((s * θ : ℕ) : ZMod (p * q))).val, ZMod.val_lt _, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, ZMod.natCast_zmod_val]
    ring
  refine ⟨s * θ + j, ?_⟩
  rw [kaplan_formula p q s hpq hps hqs f hfs, kaplan_formula p q r hpq hpr hqr f hf]
  have h2p := hp.out.two_le
  have h2q := hq.out.two_le
  have hpq2 : p + q ≤ p * q := by nlinarith
  have key : ∀ t, t < p * q → kaplanB p q s f (s * θ + j) t = kaplanB p q r f k t := by
    intro t ht
    rw [kaplanB_alt p q s hcs f hfs _ t ht, kaplanB_alt p q r hc f hf k t ht]
    have hmod : s * θ + j + p * q - t ≡ k + p * q - t [MOD p * q] := by
      apply Nat.ModEq.add_right_cancel' t
      rw [Nat.sub_add_cancel (show t ≤ s * θ + j + p * q by omega),
        Nat.sub_add_cancel (show t ≤ k + p * q by omega)]
      exact Nat.ModEq.add_right _ hjk
    have hsame : f (s * θ + j + p * q - t) = f (k + p * q - t) :=
      kaplan_unique p q r hc _ _ _ _ (hf _).1 (hf _).1 (hf _).2 (hf _).2 hmod
    rw [hsame]
    have e1 : s * f (k + p * q - t) ≤ s * θ + j ↔ f (k + p * q - t) ≤ θ := by
      constructor
      · intro h
        by_contra hx
        push_neg at hx
        nlinarith
      · intro h
        nlinarith
    have e2 : r * f (k + p * q - t) ≤ k ↔ f (k + p * q - t) ≤ θ := by
      rw [hθ, Nat.le_div_iff_mul_le hr0, mul_comm]
    simp only [e1, e2]
  apply Finset.sum_congr rfl
  intro m hm
  have hmp := Finset.mem_range.mp hm
  rw [key m (by omega), key (m + q) (by omega)]

/-- Kaplan: for primes r, s > pq with r ≡ s mod pq, Φ_pqr and Φ_pqs have the same coefficients. -/
theorem cyclotomic_pqr_coeffs_eq_of_modEq (p q r s : ℕ) [Fact p.Prime] [Fact q.Prime]
    [Fact r.Prime] [Fact s.Prime] (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≡ s [MOD p * q]) (hrb : p * q ≤ r) (hsb : p * q ≤ s) :
    Set.range (cyclotomic (p * q * r) ℤ).coeff = Set.range (cyclotomic (p * q * s) ℤ).coeff := by
  ext v
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨k', hk'⟩ := cyclotomic_pqr_kaplan_reduction p q r s hpq hpr hqr hps hqs hrs hsb k
    exact ⟨k', hk'⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨k', hk'⟩ := cyclotomic_pqr_kaplan_reduction p q s r hpq hps hqs hpr hqr hrs.symm hrb k
    exact ⟨k', hk'⟩

-- The house: the 2p/3 bound for p = 3 and p = 5, through Bloom's formula (1968) and Bzdęga's
-- counting bound (2010), built on Bang and the Φ_pqr identities above
open Polynomial

theorem two_thirds_p3 (q r : ℕ) [Fact q.Prime] [Fact r.Prime] (h3q : 3 < q) (hqr : q < r) (k : ℕ) :
    3 * |(cyclotomic (3 * q * r) ℤ).coeff k| ≤ 2 * 3 := by
  have h := bang 3 q r h3q hqr k
  norm_num at h
  linarith

/-! Bzdęga's residues. bzr p q r k is the a in [0, p) with a·q·r ≡ k (mod p). -/

def bzr (p q r : ℕ) (k : ℤ) : ℕ := ((k : ZMod p) * ((q * r : ℕ) : ZMod p)⁻¹).val

theorem prime_ndvd (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] (h : p ≠ q) : ¬ p ∣ q :=
  fun hd => h ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp hd)

theorem bzr_lt (p q r : ℕ) [hp : Fact p.Prime] (k : ℤ) : bzr p q r k < p := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  exact ZMod.val_lt _

theorem bz_unit (p q r : ℕ) [hp : Fact p.Prime] (hq : ¬ p ∣ q) (hr : ¬ p ∣ r) :
    ((q * r : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
  intro h
  rcases (Nat.Prime.dvd_mul hp.out).mp h with h | h
  · exact hq h
  · exact hr h

theorem bzr_spec (p q r : ℕ) [hp : Fact p.Prime] (hq : ¬ p ∣ q) (hr : ¬ p ∣ r) (k : ℤ) :
    ((bzr p q r k : ℕ) : ZMod p) * ((q * r : ℕ) : ZMod p) = (k : ZMod p) := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  unfold bzr
  rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ (bz_unit p q r hq hr), mul_one]

theorem bzr_eq (p q r : ℕ) [hp : Fact p.Prime] (hq : ¬ p ∣ q) (hr : ¬ p ∣ r) (k : ℤ) (x : ℕ)
    (hx : x < p) (h : (x : ZMod p) * ((q * r : ℕ) : ZMod p) = (k : ZMod p)) : bzr p q r k = x := by
  have e : (x : ZMod p) = (k : ZMod p) * ((q * r : ℕ) : ZMod p)⁻¹ := by
    rw [← h, mul_assoc, mul_inv_cancel₀ (bz_unit p q r hq hr), mul_one]
  unfold bzr
  rw [← e, ZMod.val_natCast_of_lt hx]

theorem bzr_shift_mul (p q r : ℕ) (k j : ℤ) : bzr p q r (k - p * j) = bzr p q r k := by
  unfold bzr
  congr 2
  push_cast
  rw [ZMod.natCast_self]
  ring

theorem bzr_zero (p q r : ℕ) : bzr p q r 0 = 0 := by
  simp [bzr]

theorem bzr_sub_qr (p q r : ℕ) [hp : Fact p.Prime] (hq : ¬ p ∣ q) (hr : ¬ p ∣ r) (k : ℤ) :
    bzr p q r (k - q * r) = if bzr p q r k = 0 then p - 1 else bzr p q r k - 1 := by
  have hs := bzr_spec p q r hq hr k
  have hlt := bzr_lt p q r k
  have hp1 := hp.out.one_lt
  split_ifs with h
  · apply bzr_eq p q r hq hr _ _ (by omega)
    rw [h] at hs
    push_cast [Nat.cast_sub hp1.le] at hs ⊢
    rw [ZMod.natCast_self]
    linear_combination hs
  · apply bzr_eq p q r hq hr _ _ (by omega)
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)] at hs ⊢
    linear_combination hs

/-! T(k) = a·qr + b·rp + c·pq - k, a multiple of pqr (Bzdęga's F_k is T(k)/pqr). -/

def bzT (p q r : ℕ) (k : ℤ) : ℤ :=
  (bzr p q r k : ℤ) * (q * r) + (bzr q r p k : ℤ) * (r * p) + (bzr r p q k : ℤ) * (p * q) - k

theorem bzT_rot (p q r : ℕ) (k : ℤ) : bzT q r p k = bzT p q r k := by
  unfold bzT
  ring

theorem bzT_dvd_p (p q r : ℕ) [Fact p.Prime] (hq : ¬ p ∣ q) (hr : ¬ p ∣ r) (k : ℤ) :
    (p : ℤ) ∣ bzT p q r k := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h1 := bzr_spec p q r hq hr k
  unfold bzT
  push_cast at h1 ⊢
  linear_combination h1 + ((bzr q r p k : ZMod p) * r + (bzr r p q k : ZMod p) * q) * (ZMod.natCast_self p)

theorem bzT_dvd (p q r : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (k : ℤ) : (p : ℤ) * q * r ∣ bzT p q r k := by
  have d1 := bzT_dvd_p p q r (prime_ndvd p q hpq) (prime_ndvd p r hpr) k
  have d2 : (q : ℤ) ∣ bzT p q r k := by
    rw [← bzT_rot]; exact bzT_dvd_p q r p (prime_ndvd q r hqr) (prime_ndvd q p hpq.symm) k
  have d3 : (r : ℤ) ∣ bzT p q r k := by
    rw [← bzT_rot, ← bzT_rot]
    exact bzT_dvd_p r p q (prime_ndvd r p hpr.symm) (prime_ndvd r q hqr.symm) k
  have c12 : IsCoprime (p : ℤ) q := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp.out hq.out).mpr hpq)
  have c13 : IsCoprime (p : ℤ) r := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp.out hr.out).mpr hpr)
  have c23 : IsCoprime (q : ℤ) r := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hq.out hr.out).mpr hqr)
  exact (IsCoprime.mul_left c13 c23).mul_dvd (c12.mul_dvd d1 d2) d3

theorem bzT_ge (p q r : ℕ) (k : ℤ) : -k ≤ bzT p q r k := by
  unfold bzT
  have h1 : (0 : ℤ) ≤ (bzr p q r k : ℤ) * (q * r) := by positivity
  have h2 : (0 : ℤ) ≤ (bzr q r p k : ℤ) * (r * p) := by positivity
  have h3 : (0 : ℤ) ≤ (bzr r p q k : ℤ) * (p * q) := by positivity
  linarith

theorem bzT_nonneg (p q r : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (k : ℤ) (hk : k < p * q * r) : 0 ≤ bzT p q r k := by
  obtain ⟨F, hF⟩ := bzT_dvd p q r hpq hqr hpr k
  have hge := bzT_ge p q r k
  have hP : (0 : ℤ) < p * q * r := by
    have := hp.out.pos; have := hq.out.pos; have := hr.out.pos; positivity
  rw [hF] at hge ⊢
  have : -1 < F := by
    by_contra hc
    push_neg at hc
    nlinarith
  have : 0 ≤ F := by omega
  positivity

theorem bzT_pos_of_neg (p q r : ℕ) (k : ℤ) (hk : k < 0) : bzT p q r k ≠ 0 := by
  have := bzT_ge p q r k
  omega

theorem bzT_zero (p q r : ℕ) : bzT p q r 0 = 0 := by
  simp [bzT, bzr_zero]

/-- Shifting k by q·r changes T only when a = 0. -/
theorem bzT_sub_qr (p q r : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (k : ℤ) :
    bzT p q r (k - q * r) = bzT p q r k + if bzr p q r k = 0 then (p : ℤ) * q * r else 0 := by
  have hb : bzr q r p (k - q * r) = bzr q r p k := bzr_shift_mul q r p k r
  have hc : bzr r p q (k - q * r) = bzr r p q k := by
    rw [show k - (q : ℤ) * r = k - r * q by ring]
    exact bzr_shift_mul r p q k q
  have ha := bzr_sub_qr p q r (prime_ndvd p q hpq) (prime_ndvd p r hpr) k
  have hp1 := hp.out.one_lt
  unfold bzT
  rw [ha, hb, hc]
  by_cases h : bzr p q r k = 0
  · rw [if_pos h, if_pos h, h]
    push_cast [Nat.cast_sub hp1.le]
    ring
  · rw [if_neg h, if_neg h]
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)]
    ring

theorem bzT_sub_rp (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (k : ℤ) :
    bzT p q r (k - r * p) = bzT p q r k + if bzr q r p k = 0 then (p : ℤ) * q * r else 0 := by
  rw [← bzT_rot p q r, ← bzT_rot p q r k, bzT_sub_qr q r p hqr hpr.symm hpq.symm k]
  ring

theorem bzT_sub_pq (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (k : ℤ) :
    bzT p q r (k - p * q) = bzT p q r k + if bzr r p q k = 0 then (p : ℤ) * q * r else 0 := by
  rw [bzT_rot r p q, bzT_rot r p q k, bzT_sub_qr r p q hpr.symm hpq hqr.symm k]
  ring

/-- the indicator of k being a sum a·qr + b·rp + c·pq (for k < pqr: T(k) = 0) -/
noncomputable def bzs (p q r : ℕ) (k : ℤ) : ℤ := if bzT p q r k = 0 then 1 else 0

theorem bzs_neg (p q r : ℕ) (k : ℤ) (hk : k < 0) : bzs p q r k = 0 := by
  simp [bzs, bzT_pos_of_neg p q r k hk]

/-- Inclusion–exclusion over the three generators: below pqr the representation is unique. -/
theorem bzs_alt (p q r : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (n : ℤ) (hn0 : 0 ≤ n) (hn : n < p * q * r) :
    bzs p q r n - bzs p q r (n - q * r) - bzs p q r (n - r * p) - bzs p q r (n - p * q) +
      bzs p q r (n - q * r - r * p) + bzs p q r (n - q * r - p * q) +
      bzs p q r (n - r * p - p * q) - bzs p q r (n - q * r - r * p - p * q) =
      if n = 0 then 1 else 0 := by
  have hP : (0 : ℤ) < p * q * r := by
    have := hp.out.pos; have := hq.out.pos; have := hr.out.pos; positivity
  have hT := bzT_nonneg p q r hpq hqr hpr n hn
  -- b and c do not move under a shift by q·r, and so on
  have b1 : bzr q r p (n - q * r) = bzr q r p n := bzr_shift_mul q r p n r
  have c1 : bzr r p q (n - q * r) = bzr r p q n := by
    rw [show n - (q : ℤ) * r = n - r * q by ring]; exact bzr_shift_mul r p q n q
  have c2 : bzr r p q (n - r * p) = bzr r p q n := bzr_shift_mul r p q n p
  have c12 : bzr r p q (n - q * r - r * p) = bzr r p q n := by
    rw [bzr_shift_mul r p q (n - q * r) p, c1]
  have t1 := bzT_sub_qr p q r hpq hqr hpr n
  have t2 := bzT_sub_rp p q r hpq hqr hpr n
  have t3 := bzT_sub_pq p q r hpq hqr hpr n
  have t12 := bzT_sub_rp p q r hpq hqr hpr (n - q * r)
  have t13 := bzT_sub_pq p q r hpq hqr hpr (n - q * r)
  have t23 := bzT_sub_pq p q r hpq hqr hpr (n - r * p)
  have t123 := bzT_sub_pq p q r hpq hqr hpr (n - q * r - r * p)
  rw [b1] at t12
  rw [c1] at t13
  rw [c2] at t23
  rw [c12, t12, t1] at t123
  rw [t1] at t12 t13
  rw [t2] at t23
  unfold bzs
  rw [t1, t2, t3, t12, t13, t23, t123]
  by_cases h0 : n = 0
  · subst h0
    simp [bzT_zero, bzr_zero]
    intro h
    linarith
  · have hz : ¬ (bzT p q r n = 0 ∧ bzr p q r n = 0 ∧ bzr q r p n = 0 ∧ bzr r p q n = 0) := by
      rintro ⟨h1, h2, h3, h4⟩
      unfold bzT at h1
      rw [h2, h3, h4] at h1
      simp at h1
      exact h0 h1
    rw [if_neg h0]
    generalize bzT p q r n = T at hT hz ⊢
    generalize (p : ℤ) * q * r = P at hP ⊢
    by_cases ha : bzr p q r n = 0 <;> by_cases hb : bzr q r p n = 0 <;>
      by_cases hc : bzr r p q n = 0 <;>
      simp only [ha, hb, hc, eq_self_iff_true, ↓reduceIte, add_zero] <;> split_ifs <;> omega

/-! Bloom's formula (1968): each coefficient of Φ_pqr below pqr is a sum of p four-term counts. -/

theorem cyclotomic_pqr_bloom_identity (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) :
    cyclotomic (p * q * r) ℤ * ((X - 1) * (X ^ (q * r) - 1) * (X ^ (r * p) - 1) * (X ^ (p * q) - 1)) =
      (X ^ (p * q * r) - 1) * (X ^ p - 1) * (X ^ q - 1) * (X ^ r - 1) := by
  have h1 := cyclotomic_pqr_mul p q r hpr hqr
  have h2 := cyclotomic_prime_mul_prime_identity p q hpq
  have h3 := congrArg (expand ℤ r) h2
  simp only [map_mul, map_sub, map_one, map_pow, expand_X] at h3
  rw [← h1] at h3
  have e1 : ((X : ℤ[X]) ^ r) ^ p = X ^ (r * p) := by rw [← pow_mul]
  have e2 : ((X : ℤ[X]) ^ r) ^ q = X ^ (q * r) := by rw [← pow_mul, mul_comm r q]
  have e3 : ((X : ℤ[X]) ^ r) ^ (p * q) = X ^ (p * q * r) := by rw [← pow_mul, mul_comm r (p * q)]
  rw [e1, e2, e3] at h3
  linear_combination (X ^ p - 1) * (X ^ q - 1) * h3 -
    (cyclotomic (p * q * r) ℤ * (X ^ (q * r) - 1) * (X ^ (r * p) - 1)) * h2

noncomputable def bzP (p q r : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (p * q * r), C (bzs p q r k) * X ^ k

theorem bzP_coeff (p q r n : ℕ) :
    (bzP p q r).coeff n = if n < p * q * r then bzs p q r n else 0 := by
  unfold bzP
  rw [tern_coeff_sum]
  simp [coeff_C_mul_X_pow, Finset.mem_range]

theorem bzP_shift_coeff (p q r e n : ℕ) (hn : n < p * q * r) :
    (bzP p q r * X ^ e).coeff n = bzs p q r ((n : ℤ) - e) := by
  rw [coeff_mul_X_pow']
  split_ifs with h
  · rw [bzP_coeff, if_pos (by omega), Nat.cast_sub h]
  · rw [bzs_neg _ _ _ _ (by omega)]

theorem bzP_inv (p q r : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) :
    (X : ℤ[X]) ^ (p * q * r) ∣
      bzP p q r * ((X ^ (q * r) - 1) * (X ^ (r * p) - 1) * (X ^ (p * q) - 1)) + 1 := by
  rw [X_pow_dvd_iff]
  intro d hd
  have e : bzP p q r * ((X ^ (q * r) - 1) * (X ^ (r * p) - 1) * (X ^ (p * q) - 1)) + 1 =
      bzP p q r * X ^ (q * r + r * p + p * q) - bzP p q r * X ^ (q * r + r * p) -
        bzP p q r * X ^ (q * r + p * q) - bzP p q r * X ^ (r * p + p * q) +
        bzP p q r * X ^ (q * r) + bzP p q r * X ^ (r * p) + bzP p q r * X ^ (p * q) -
        bzP p q r * X ^ 0 + 1 := by ring
  rw [e]
  simp only [coeff_add, coeff_sub, bzP_shift_coeff p q r _ d hd, coeff_one]
  have alt := bzs_alt p q r hpq hqr hpr d (by positivity) (by exact_mod_cast hd)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, sub_add_eq_sub_sub, sub_zero]
  split_ifs at alt ⊢ <;> omega

theorem bloom (p q r : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (n : ℕ) (hn : n < p * q * r) :
    (cyclotomic (p * q * r) ℤ).coeff n = ∑ i ∈ Finset.range p,
      (bzs p q r ((n : ℤ) - i) - bzs p q r ((n : ℤ) - i - q) - bzs p q r ((n : ℤ) - i - r) +
        bzs p q r ((n : ℤ) - i - q - r)) := by
  have hWm : (∑ i ∈ Finset.range p,
      ((X : ℤ[X]) ^ i - X ^ (i + q) - X ^ (i + r) + X ^ (i + q + r))) * (X - 1) =
      (X ^ p - 1) * (X ^ q - 1) * (X ^ r - 1) := by
    have g := geom_sum_mul (X : ℤ[X]) p
    have hW : (∑ i ∈ Finset.range p, ((X : ℤ[X]) ^ i - X ^ (i + q) - X ^ (i + r) + X ^ (i + q + r))) =
        (∑ i ∈ Finset.range p, (X : ℤ[X]) ^ i) * ((X ^ q - 1) * (X ^ r - 1)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hW, ← g]
    ring
  have hdiv1 := bzP_inv p q r hpq hqr hpr
  have hid := cyclotomic_pqr_bloom_identity p q r hpq hqr hpr
  have hdiv : (X : ℤ[X]) ^ (p * q * r) ∣
      (cyclotomic (p * q * r) ℤ - bzP p q r * ∑ i ∈ Finset.range p,
        ((X : ℤ[X]) ^ i - X ^ (i + q) - X ^ (i + r) + X ^ (i + q + r))) *
        ((X - 1) * (X ^ (q * r) - 1) * (X ^ (r * p) - 1) * (X ^ (p * q) - 1)) := by
    have e : (cyclotomic (p * q * r) ℤ - bzP p q r * ∑ i ∈ Finset.range p,
        ((X : ℤ[X]) ^ i - X ^ (i + q) - X ^ (i + r) + X ^ (i + q + r))) *
        ((X - 1) * (X ^ (q * r) - 1) * (X ^ (r * p) - 1) * (X ^ (p * q) - 1)) =
        X ^ (p * q * r) * ((X ^ p - 1) * (X ^ q - 1) * (X ^ r - 1)) -
          (bzP p q r * ((X ^ (q * r) - 1) * (X ^ (r * p) - 1) * (X ^ (p * q) - 1)) + 1) *
            ((X ^ p - 1) * (X ^ q - 1) * (X ^ r - 1)) := by
      linear_combination hid - bzP p q r * ((X ^ (q * r) - 1) * (X ^ (r * p) - 1) * (X ^ (p * q) - 1)) * hWm
    rw [e]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left hdiv1 _)
  have hq0 : q * r ≠ 0 := Nat.mul_ne_zero hq.out.ne_zero hr.out.ne_zero
  have hr0 : r * p ≠ 0 := Nat.mul_ne_zero hr.out.ne_zero hp.out.ne_zero
  have hp0 : p * q ≠ 0 := Nat.mul_ne_zero hp.out.ne_zero hq.out.ne_zero
  have hD0 : ((X - 1) * (X ^ (q * r) - 1) * (X ^ (r * p) - 1) * (X ^ (p * q) - 1) : ℤ[X]).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]
    simp [zero_pow hq0, zero_pow hr0, zero_pow hp0]
  obtain ⟨E, hE⟩ : (X : ℤ[X]) ∣
      ((X - 1) * (X ^ (q * r) - 1) * (X ^ (r * p) - 1) * (X ^ (p * q) - 1) : ℤ[X]) - 1 := by
    rw [X_dvd_iff, coeff_sub, hD0]
    simp
  have hcop : IsCoprime (X : ℤ[X])
      ((X - 1) * (X ^ (q * r) - 1) * (X ^ (r * p) - 1) * (X ^ (p * q) - 1)) :=
    ⟨-E, 1, by linear_combination hE⟩
  have hdvd := (hcop.pow_left (m := p * q * r)).dvd_of_dvd_mul_right hdiv
  have hc := (X_pow_dvd_iff.mp hdvd) n hn
  rw [coeff_sub, sub_eq_zero] at hc
  rw [hc, Finset.mul_sum, tern_coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show bzP p q r * ((X : ℤ[X]) ^ i - X ^ (i + q) - X ^ (i + r) + X ^ (i + q + r)) =
      bzP p q r * X ^ i - bzP p q r * X ^ (i + q) - bzP p q r * X ^ (i + r) +
        bzP p q r * X ^ (i + q + r) by ring]
  simp only [coeff_add, coeff_sub, bzP_shift_coeff p q r _ n hn, Nat.cast_add, sub_add_eq_sub_sub]

/-! Bzdęga's bound (2010), part 2: the counting argument. -/

def bzi (p q : ℕ) : ℕ := ((q : ZMod p)⁻¹).val

theorem bzi_lt (p q : ℕ) [hp : Fact p.Prime] : bzi p q < p := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  exact ZMod.val_lt _

theorem bzi_spec (p q : ℕ) [hp : Fact p.Prime] (hq : ¬ p ∣ q) : ((bzi p q : ℕ) : ZMod p) * q = 1 := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have hu : (q : ZMod p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
    exact hq
  unfold bzi
  rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hu]

theorem bzi_pos (p q : ℕ) [Fact p.Prime] (hq : ¬ p ∣ q) : 0 < bzi p q := by
  have h := bzi_spec p q hq
  rcases Nat.eq_zero_or_pos (bzi p q) with h0 | h0
  · rw [h0] at h
    simp at h
  · exact h0

/-- r·r⁻¹ (mod p) + p·p⁻¹ (mod r) = 1 + p·r -/
theorem bzi_pair (p r : ℕ) [hp : Fact p.Prime] [hr : Fact r.Prime] (hpr : p ≠ r) :
    (bzi p r : ℤ) * r + (bzi r p : ℤ) * p = 1 + p * r := by
  have h1 := bzi_spec p r (prime_ndvd p r hpr)
  have h2 := bzi_spec r p (prime_ndvd r p hpr.symm)
  have l1 := bzi_lt p r
  have l2 := bzi_lt r p
  have p1 := bzi_pos p r (prime_ndvd p r hpr)
  have p2 := bzi_pos r p (prime_ndvd r p hpr.symm)
  have d1 : (p : ℤ) ∣ (bzi p r : ℤ) * r + (bzi r p : ℤ) * p - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_self]
    linear_combination h1
  have d2 : (r : ℤ) ∣ (bzi p r : ℤ) * r + (bzi r p : ℤ) * p - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_self]
    linear_combination h2
  have c : IsCoprime (p : ℤ) r :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp.out hr.out).mpr hpr)
  obtain ⟨t, ht⟩ := c.mul_dvd d1 d2
  have a1 : (bzi p r : ℤ) ≤ p - 1 := by omega
  have a2 : (bzi r p : ℤ) ≤ r - 1 := by omega
  have b1 : (1 : ℤ) ≤ bzi p r := by omega
  have b2 : (1 : ℤ) ≤ bzi r p := by omega
  have hr0 : (0 : ℤ) ≤ r := by positivity
  have hp0 : (0 : ℤ) ≤ p := by positivity
  have u1 : (bzi p r : ℤ) * r ≤ (p - 1) * r := mul_le_mul_of_nonneg_right a1 hr0
  have u2 : (bzi r p : ℤ) * p ≤ (r - 1) * p := mul_le_mul_of_nonneg_right a2 hp0
  have v1 : (1 : ℤ) * r ≤ (bzi p r : ℤ) * r := mul_le_mul_of_nonneg_right b1 hr0
  have v2 : (1 : ℤ) * p ≤ (bzi r p : ℤ) * p := mul_le_mul_of_nonneg_right b2 hp0
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
  have hr2 : (2 : ℤ) ≤ r := by exact_mod_cast hr.out.two_le
  have hpr0 : (0 : ℤ) < p * r := by positivity
  have t1 : 0 < t := by
    by_contra hc
    push_neg at hc
    nlinarith
  have t2 : t < 2 := by
    by_contra hc
    push_neg at hc
    nlinarith
  have : t = 1 := by omega
  subst this
  linarith

theorem bzr_sub (p q r : ℕ) [hp : Fact p.Prime] (hq : ¬ p ∣ q) (hr : ¬ p ∣ r) (k j : ℤ) (d : ℕ)
    (hd : d < p) (hdj : (d : ZMod p) * ((q * r : ℕ) : ZMod p) = (j : ZMod p)) :
    bzr p q r (k - j) =
      if bzr p q r k < d then bzr p q r k + p - d else bzr p q r k - d := by
  have hs := bzr_spec p q r hq hr k
  have hlt := bzr_lt p q r k
  split_ifs with h
  · apply bzr_eq p q r hq hr _ _ (by omega)
    push_cast [Nat.cast_sub (show d ≤ bzr p q r k + p by omega)] at hs hdj ⊢
    rw [ZMod.natCast_self]
    linear_combination hs - hdj
  · apply bzr_eq p q r hq hr _ _ (by omega)
    push_cast [Nat.cast_sub (show d ≤ bzr p q r k by omega)] at hs hdj ⊢
    linear_combination hs - hdj

theorem bzr_sub_q (p q r : ℕ) [Fact p.Prime] (hq : ¬ p ∣ q) (hr : ¬ p ∣ r) (k : ℤ) :
    bzr p q r (k - q) =
      if bzr p q r k < bzi p r then bzr p q r k + p - bzi p r else bzr p q r k - bzi p r :=
  bzr_sub p q r hq hr k q (bzi p r) (bzi_lt p r) (by
    have h := bzi_spec p r hr
    push_cast
    linear_combination (q : ZMod p) * h)

theorem bzr_sub_r (p q r : ℕ) [Fact p.Prime] (hq : ¬ p ∣ q) (hr : ¬ p ∣ r) (k : ℤ) :
    bzr p q r (k - r) =
      if bzr p q r k < bzi p q then bzr p q r k + p - bzi p q else bzr p q r k - bzi p q :=
  bzr_sub p q r hq hr k r (bzi p q) (bzi_lt p q) (by
    have h := bzi_spec p q hq
    push_cast
    linear_combination (r : ZMod p) * h)

theorem bzr_swap (p q r : ℕ) (k : ℤ) : bzr p r q k = bzr p q r k := by
  unfold bzr
  rw [Nat.mul_comm r q]

theorem bzT_swap (p q r : ℕ) (k : ℤ) : bzT p r q k = bzT p q r k := by
  unfold bzT
  rw [bzr_swap p q r, bzr_swap r p q, bzr_swap q r p]
  ring

/-- Shifting k by q: T moves by a multiple of pqr fixed by two carries. -/
theorem bzT_sub_q (p q r : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (k : ℤ) :
    bzT p q r (k - q) = bzT p q r k + (p : ℤ) * q * r *
      ((if bzr p q r k < bzi p r then 1 else 0) + (if bzr r p q k < bzi r p then 1 else 0) - 1) := by
  have ha := bzr_sub_q p q r (prime_ndvd p q hpq) (prime_ndvd p r hpr) k
  have hb : bzr q r p (k - q) = bzr q r p k := by
    have := bzr_shift_mul q r p k 1
    rwa [mul_one] at this
  have hc := bzr_sub_r r p q (prime_ndvd r p hpr.symm) (prime_ndvd r q hqr.symm) k
  have pairZ := bzi_pair p r hpr
  have l1 := bzr_lt p q r k
  have l2 := bzr_lt r p q k
  have i1 := bzi_lt p r
  have i2 := bzi_lt r p
  unfold bzT
  rw [ha, hb, hc]
  by_cases h1 : bzr p q r k < bzi p r <;> by_cases h2 : bzr r p q k < bzi r p <;>
    simp only [h1, h2, ↓reduceIte]
  · push_cast [Nat.cast_sub (show bzi p r ≤ bzr p q r k + p by omega),
      Nat.cast_sub (show bzi r p ≤ bzr r p q k + r by omega)]
    linear_combination (-(q : ℤ)) * pairZ
  · push_cast [Nat.cast_sub (show bzi p r ≤ bzr p q r k + p by omega),
      Nat.cast_sub (show bzi r p ≤ bzr r p q k by omega)]
    linear_combination (-(q : ℤ)) * pairZ
  · push_cast [Nat.cast_sub (show bzi p r ≤ bzr p q r k by omega),
      Nat.cast_sub (show bzi r p ≤ bzr r p q k + r by omega)]
    linear_combination (-(q : ℤ)) * pairZ
  · push_cast [Nat.cast_sub (show bzi p r ≤ bzr p q r k by omega),
      Nat.cast_sub (show bzi r p ≤ bzr r p q k by omega)]
    linear_combination (-(q : ℤ)) * pairZ

theorem bzT_sub_r (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (k : ℤ) :
    bzT p q r (k - r) = bzT p q r k + (p : ℤ) * q * r *
      ((if bzr p q r k < bzi p q then 1 else 0) + (if bzr q r p k < bzi q p then 1 else 0) - 1) := by
  have h := bzT_sub_q p r q hpr hqr.symm hpq k
  rw [bzT_swap p q r (k - r), bzT_swap p q r k, bzr_swap p q r, bzr_swap q r p] at h
  linear_combination h

/-- F(k) = T(k)/pqr, Bzdęga's F_k. -/
def bzF (p q r : ℕ) (k : ℤ) : ℤ := bzT p q r k / ((p : ℤ) * q * r)

theorem bzF_spec (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (k : ℤ) :
    bzT p q r k = bzF p q r k * ((p : ℤ) * q * r) :=
  (Int.ediv_mul_cancel (bzT_dvd p q r hpq hqr hpr k)).symm

theorem bzP_ne (p q r : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime] :
    (p : ℤ) * q * r ≠ 0 := by
  have := hp.out.pos; have := hq.out.pos; have := hr.out.pos
  positivity

theorem bzF_sub_q (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (k : ℤ) :
    bzF p q r (k - q) = bzF p q r k +
      ((if bzr p q r k < bzi p r then 1 else 0) + (if bzr r p q k < bzi r p then 1 else 0) - 1) := by
  have h := bzT_sub_q p q r hpq hqr hpr k
  rw [bzF_spec p q r hpq hqr hpr (k - q), bzF_spec p q r hpq hqr hpr k] at h
  exact mul_right_cancel₀ (bzP_ne p q r) (by linear_combination h)

theorem bzF_sub_r (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (k : ℤ) :
    bzF p q r (k - r) = bzF p q r k +
      ((if bzr p q r k < bzi p q then 1 else 0) + (if bzr q r p k < bzi q p then 1 else 0) - 1) := by
  have h := bzT_sub_r p q r hpq hqr hpr k
  rw [bzF_spec p q r hpq hqr hpr (k - r), bzF_spec p q r hpq hqr hpr k] at h
  exact mul_right_cancel₀ (bzP_ne p q r) (by linear_combination h)

theorem bzs_F (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (k : ℤ) :
    bzs p q r k = if bzF p q r k = 0 then 1 else 0 := by
  unfold bzs
  rw [bzF_spec p q r hpq hqr hpr k]
  by_cases h : bzF p q r k = 0
  · simp [h]
  · rw [if_neg (mul_ne_zero h (bzP_ne p q r)), if_neg h]

theorem bzF_range (p q r : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (k : ℤ) (hk : k < p * q * r)
    (hk' : -((q : ℤ) * r + r * p + p * q) < k) : 0 ≤ bzF p q r k ∧ bzF p q r k ≤ 2 := by
  have hT := bzF_spec p q r hpq hqr hpr k
  have hP : (0 : ℤ) < p * q * r := by
    have := hp.out.pos; have := hq.out.pos; have := hr.out.pos; positivity
  have h0 := bzT_nonneg p q r hpq hqr hpr k hk
  have la := bzr_lt p q r k
  have lb := bzr_lt q r p k
  have lc := bzr_lt r p q k
  have e1 : (bzr p q r k : ℤ) * (q * r) ≤ (p - 1) * (q * r) :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have e2 : (bzr q r p k : ℤ) * (r * p) ≤ (q - 1) * (r * p) :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have e3 : (bzr r p q k : ℤ) * (p * q) ≤ (r - 1) * (p * q) :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have hup : bzT p q r k < 3 * (p * q * r) := by
    unfold bzT
    linarith
  rw [hT] at h0 hup
  constructor
  · by_contra hc
    push_neg at hc
    nlinarith
  · by_contra hc
    push_neg at hc
    nlinarith

theorem bzF_zero_le (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (k : ℤ) (h : bzF p q r k = 0) :
    (bzr p q r k : ℤ) * (q * r) ≤ k := by
  have hT := bzF_spec p q r hpq hqr hpr k
  rw [h, zero_mul] at hT
  unfold bzT at hT
  have : (0 : ℤ) ≤ (bzr q r p k : ℤ) * (r * p) := by positivity
  have : (0 : ℤ) ≤ (bzr r p q k : ℤ) * (p * q) := by positivity
  linarith

theorem bzF_two_le (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (k : ℤ) (h : bzF p q r k = 2) :
    k + r * p + p * q ≤ (bzr p q r k : ℤ) * (q * r) := by
  have hT := bzF_spec p q r hpq hqr hpr k
  rw [h] at hT
  unfold bzT at hT
  have lb := bzr_lt q r p k
  have lc := bzr_lt r p q k
  have e2 : (bzr q r p k : ℤ) * (r * p) ≤ (q - 1) * (r * p) :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have e3 : (bzr r p q k : ℤ) * (p * q) ≤ (r - 1) * (p * q) :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  linarith

theorem bz_z (p q r : ℕ) [Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (k : ℤ) (n : ℕ) (hk : k ≤ n) :
    bzF p q r k ≠ 0 ∨ bzr p q r k ≤ n / (q * r) := by
  by_cases h : bzF p q r k = 0
  · right
    have h1 := bzF_zero_le p q r hpq hqr hpr k h
    have h0 : 0 < q * r := Nat.mul_pos hq.out.pos hr.out.pos
    rw [Nat.le_div_iff_mul_le h0]
    have : ((bzr p q r k * (q * r) : ℕ) : ℤ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  · left
    exact h

theorem bz_w (p q r : ℕ) [Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (k : ℤ) (n : ℕ) (hk : (n : ℤ) < k + r * p + p * q) :
    bzF p q r k ≠ 2 ∨ n / (q * r) < bzr p q r k := by
  by_cases h : bzF p q r k = 2
  · right
    have h1 := bzF_two_le p q r hpq hqr hpr k h
    have h0 : 0 < q * r := Nat.mul_pos hq.out.pos hr.out.pos
    rw [Nat.div_lt_iff_lt_mul h0]
    have : (n : ℤ) < ((bzr p q r k * (q * r) : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  · left
    exact h

/-- Bzdęga's weights: how much a residue a can add to (U) or take from (L) a coefficient. -/
def bzU (p M m g a : ℕ) : ℤ :=
  (if M + m ≤ p + a ∧ a < m then 1 else 0) +
  (if a + p < M + m ∧ a ≤ g ∧ g + M + m < a + 2 * p then 1 else 0) +
  (if M + m ≤ a ∧ a ≤ g + M + m ∧ g < a then 1 else 0)

def bzL (p M m g a : ℕ) : ℤ :=
  (if M ≤ a ∧ a < M + m then 1 else 0) +
  (if m ≤ a ∧ a < M ∧ a ≤ g + m ∧ g + M < a + p then 1 else 0)

theorem bzU_nonneg (p M m g a : ℕ) : 0 ≤ bzU p M m g a := by
  unfold bzU
  split_ifs <;> norm_num

theorem bzL_nonneg (p M m g a : ℕ) : 0 ≤ bzL p M m g a := by
  unfold bzL
  split_ifs <;> norm_num

set_option maxHeartbeats 4000000 in
/-- The local step: one four-term count against the weights of its residue. -/
theorem bz_local (p qi ri g a0 a1 a2 a3 : ℕ) (F0 F1 F2 F3 X Y : ℤ)
    (hqi : 0 < qi) (hqi' : qi < p) (hri : 0 < ri) (hri' : ri < p) (ha0 : a0 < p) (hg : g < p)
    (hX : X = 0 ∨ X = 1) (hY : Y = 0 ∨ Y = 1)
    (ha1 : a1 = if a0 < ri then a0 + p - ri else a0 - ri)
    (ha2 : a2 = if a0 < qi then a0 + p - qi else a0 - qi)
    (ha3 : a3 = if a1 < qi then a1 + p - qi else a1 - qi)
    (hF1 : F1 = F0 + ((if a0 < ri then 1 else 0) + X - 1))
    (hF2 : F2 = F0 + ((if a0 < qi then 1 else 0) + Y - 1))
    (hF3 : F3 = F1 + ((if a1 < qi then 1 else 0) + Y - 1))
    (r0 : 0 ≤ F0 ∧ F0 ≤ 2) (r1 : 0 ≤ F1 ∧ F1 ≤ 2) (r2 : 0 ≤ F2 ∧ F2 ≤ 2) (r3 : 0 ≤ F3 ∧ F3 ≤ 2)
    (z0 : F0 ≠ 0 ∨ a0 ≤ g) (z1 : F1 ≠ 0 ∨ a1 ≤ g) (z2 : F2 ≠ 0 ∨ a2 ≤ g) (z3 : F3 ≠ 0 ∨ a3 ≤ g)
    (w0 : F0 ≠ 2 ∨ g < a0) (w1 : F1 ≠ 2 ∨ g < a1) (w2 : F2 ≠ 2 ∨ g < a2) (w3 : F3 ≠ 2 ∨ g < a3) :
    ((if F0 = 0 then 1 else 0) - (if F1 = 0 then 1 else 0) - (if F2 = 0 then 1 else 0) +
      (if F3 = 0 then 1 else 0) : ℤ) ≤ bzU p (max qi ri) (min qi ri) g a0 ∧
    -((if F0 = 0 then 1 else 0) - (if F1 = 0 then 1 else 0) - (if F2 = 0 then 1 else 0) +
      (if F3 = 0 then 1 else 0) : ℤ) ≤ bzL p (max qi ri) (min qi ri) g a0 := by
  have hF0 : F0 = 0 ∨ F0 = 1 ∨ F0 = 2 := by omega
  split_ifs at ha1 ha2 ha3 hF1 hF2 hF3 <;>
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;>
    rcases hF0 with rfl | rfl | rfl <;>
    subst hF1 hF2 hF3 <;>
    (try norm_num) <;>
    unfold bzU bzL <;> constructor <;> split_ifs <;> omega

theorem bz_sums (p q r : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime] :
    (p : ℤ) + q + r < q * r + r * p + p * q ∧ (p : ℤ) + q + r ≤ r * p + p * q := by
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
  have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast hq.out.two_le
  have hr2 : (2 : ℤ) ≤ r := by exact_mod_cast hr.out.two_le
  constructor <;>
    nlinarith [mul_nonneg (sub_nonneg.2 hp2) (sub_nonneg.2 hq2),
      mul_nonneg (sub_nonneg.2 hp2) (sub_nonneg.2 hr2), mul_nonneg (sub_nonneg.2 hq2) (sub_nonneg.2 hr2)]

/-- Each of Bloom's four-term counts is bounded by Bzdęga's weights of its residue. -/
theorem bz_term (p q r : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (n i : ℕ) (hn : n < p * q * r) (hi : i < p) :
    bzs p q r ((n : ℤ) - i) - bzs p q r ((n : ℤ) - i - q) - bzs p q r ((n : ℤ) - i - r) +
        bzs p q r ((n : ℤ) - i - q - r) ≤
      bzU p (max (bzi p q) (bzi p r)) (min (bzi p q) (bzi p r)) (n / (q * r)) (bzr p q r ((n : ℤ) - i)) ∧
    -(bzs p q r ((n : ℤ) - i) - bzs p q r ((n : ℤ) - i - q) - bzs p q r ((n : ℤ) - i - r) +
        bzs p q r ((n : ℤ) - i - q - r)) ≤
      bzL p (max (bzi p q) (bzi p r)) (min (bzi p q) (bzi p r)) (n / (q * r)) (bzr p q r ((n : ℤ) - i)) := by
  have npq := prime_ndvd p q hpq
  have npr := prime_ndvd p r hpr
  set k : ℤ := (n : ℤ) - i with hk
  have hb : bzr q r p (k - q) = bzr q r p k := by
    have := bzr_shift_mul q r p k 1
    rwa [mul_one] at this
  rw [bzs_F p q r hpq hqr hpr, bzs_F p q r hpq hqr hpr, bzs_F p q r hpq hqr hpr,
    bzs_F p q r hpq hqr hpr]
  have hF3 := bzF_sub_r p q r hpq hqr hpr (k - q)
  rw [hb] at hF3
  obtain ⟨s1, s2⟩ := bz_sums p q r
  have hP : (n : ℤ) < p * q * r := by exact_mod_cast hn
  have hip : (i : ℤ) + 1 ≤ p := by exact_mod_cast hi
  have hqr0 : 0 < q * r := Nat.mul_pos hq.out.pos hr.out.pos
  have hg : n / (q * r) < p := Nat.div_lt_of_lt_mul (by rw [show q * r * p = p * q * r by ring]; exact hn)
  have q0 : (0 : ℤ) ≤ q := by positivity
  have r0 : (0 : ℤ) ≤ r := by positivity
  have i0 : (0 : ℤ) ≤ i := by positivity
  apply bz_local p (bzi p q) (bzi p r) (n / (q * r)) (bzr p q r k) (bzr p q r (k - q))
    (bzr p q r (k - r)) (bzr p q r (k - q - r)) (bzF p q r k) (bzF p q r (k - q))
    (bzF p q r (k - r)) (bzF p q r (k - q - r))
    (if bzr r p q k < bzi r p then 1 else 0) (if bzr q r p k < bzi q p then 1 else 0)
    (bzi_pos p q npq) (bzi_lt p q) (bzi_pos p r npr) (bzi_lt p r) (bzr_lt p q r k) hg
    (by split_ifs <;> simp) (by split_ifs <;> simp)
    (bzr_sub_q p q r npq npr k) (bzr_sub_r p q r npq npr k) (bzr_sub_r p q r npq npr (k - q))
    (by rw [bzF_sub_q p q r hpq hqr hpr k])
    (by rw [bzF_sub_r p q r hpq hqr hpr k])
    (by rw [hF3])
    (bzF_range p q r hpq hqr hpr _ (by omega) (by omega))
    (bzF_range p q r hpq hqr hpr _ (by omega) (by omega))
    (bzF_range p q r hpq hqr hpr _ (by omega) (by omega))
    (bzF_range p q r hpq hqr hpr _ (by omega) (by omega))
    (bz_z p q r hpq hqr hpr _ n (by omega)) (bz_z p q r hpq hqr hpr _ n (by omega))
    (bz_z p q r hpq hqr hpr _ n (by omega)) (bz_z p q r hpq hqr hpr _ n (by omega))
    (bz_w p q r hpq hqr hpr _ n (by omega)) (bz_w p q r hpq hqr hpr _ n (by omega))
    (bz_w p q r hpq hqr hpr _ n (by omega)) (bz_w p q r hpq hqr hpr _ n (by omega))

/-- Bzdęga's bound: each coefficient of Φ_pqr is at most the total weight of the residues mod p. -/
theorem bzdega (p q r : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (n : ℕ) (hn : n < p * q * r) :
    (cyclotomic (p * q * r) ℤ).coeff n ≤ ∑ x ∈ Finset.range p,
        bzU p (max (bzi p q) (bzi p r)) (min (bzi p q) (bzi p r)) (n / (q * r)) x ∧
    -(cyclotomic (p * q * r) ℤ).coeff n ≤ ∑ x ∈ Finset.range p,
        bzL p (max (bzi p q) (bzi p r)) (min (bzi p q) (bzi p r)) (n / (q * r)) x := by
  have npq := prime_ndvd p q hpq
  have npr := prime_ndvd p r hpr
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have hinj : ∀ x ∈ Finset.range p, ∀ y ∈ Finset.range p,
      bzr p q r ((n : ℤ) - x) = bzr p q r ((n : ℤ) - y) → x = y := by
    intro x hx y hy hxy
    have hx' : x < p := Finset.mem_range.mp hx
    have hy' : y < p := Finset.mem_range.mp hy
    have h1 := bzr_spec p q r npq npr ((n : ℤ) - x)
    have h2 := bzr_spec p q r npq npr ((n : ℤ) - y)
    rw [hxy] at h1
    have h3 : ((x : ℕ) : ZMod p) = ((y : ℕ) : ZMod p) := by
      push_cast at h1 h2
      linear_combination h1 - h2
    have := congrArg ZMod.val h3
    rwa [ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy'] at this
  have hsub : (Finset.range p).image (fun i : ℕ => bzr p q r ((n : ℤ) - i)) ⊆ Finset.range p := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (bzr_lt p q r _)
  rw [bloom p q r hpq hqr hpr n hn]
  constructor
  · calc _ ≤ ∑ i ∈ Finset.range p, bzU p (max (bzi p q) (bzi p r)) (min (bzi p q) (bzi p r))
            (n / (q * r)) (bzr p q r ((n : ℤ) - i)) :=
          Finset.sum_le_sum (fun i hi => (bz_term p q r hpq hqr hpr n i hn (Finset.mem_range.mp hi)).1)
      _ = ∑ x ∈ (Finset.range p).image (fun i : ℕ => bzr p q r ((n : ℤ) - i)),
            bzU p (max (bzi p q) (bzi p r)) (min (bzi p q) (bzi p r)) (n / (q * r)) x :=
          (Finset.sum_image hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => bzU_nonneg _ _ _ _ _)
  · rw [← Finset.sum_neg_distrib]
    calc _ ≤ ∑ i ∈ Finset.range p, bzL p (max (bzi p q) (bzi p r)) (min (bzi p q) (bzi p r))
            (n / (q * r)) (bzr p q r ((n : ℤ) - i)) :=
          Finset.sum_le_sum (fun i hi => (bz_term p q r hpq hqr hpr n i hn (Finset.mem_range.mp hi)).2)
      _ = ∑ x ∈ (Finset.range p).image (fun i : ℕ => bzr p q r ((n : ℤ) - i)),
            bzL p (max (bzi p q) (bzi p r)) (min (bzi p q) (bzi p r)) (n / (q * r)) x :=
          (Finset.sum_image hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => bzL_nonneg _ _ _ _ _)

theorem cyclotomic_pqr_coeff_high (p q r : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (n : ℕ) (hn : p * q * r ≤ n) : (cyclotomic (p * q * r) ℤ).coeff n = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  rw [natDegree_cyclotomic]
  have h1 : 1 < p * q * r := by
    have := Nat.mul_le_mul (Nat.mul_le_mul hp.out.two_le hq.out.two_le) hr.out.two_le
    omega
  exact lt_of_lt_of_le (Nat.totient_lt _ h1) hn

/-- The 2p/3 bound for p = 5: every coefficient of Φ_{5qr} has absolute value at most 3. -/
theorem two_thirds_p5 (q r : ℕ) [Fact q.Prime] [Fact r.Prime] (h5q : 5 ≠ q) (hqr : q ≠ r)
    (h5r : 5 ≠ r) (n : ℕ) : 3 * |(cyclotomic (5 * q * r) ℤ).coeff n| ≤ 2 * 5 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have key : ∀ a < 5, ∀ b < 5, ∀ g < 5,
      ∑ x ∈ Finset.range 5, bzU 5 (max a b) (min a b) g x ≤ 3 ∧
      ∑ x ∈ Finset.range 5, bzL 5 (max a b) (min a b) g x ≤ 3 := by decide
  by_cases hn : n < 5 * q * r
  · obtain ⟨hu, hl⟩ := bzdega 5 q r h5q hqr h5r n hn
    have hg : n / (q * r) < 5 :=
      Nat.div_lt_of_lt_mul (by rw [show q * r * 5 = 5 * q * r by ring]; exact hn)
    obtain ⟨k1, k2⟩ := key _ (bzi_lt 5 q) _ (bzi_lt 5 r) _ hg
    have : |(cyclotomic (5 * q * r) ℤ).coeff n| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · rw [cyclotomic_pqr_coeff_high 5 q r n (by omega)]
    norm_num

-- line 198 at the café
-- Café project
theorem card_filter_range_le_of_sub_Ico (p a b : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ x ∈ Finset.range p, P x → a ≤ x ∧ x < b) :
    ((Finset.range p).filter P).card ≤ b - a := by
  calc ((Finset.range p).filter P).card ≤ (Finset.Ico a b).card := by
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_Ico]
        exact h x hx.1 hx.2
    _ = b - a := Nat.card_Ico a b

-- line 202 at the café
-- Café project
theorem card_filter_shift_mod_lt_le (p c L : ℕ) :
    ((Finset.range p).filter (fun x => (x + c) % p < L)).card ≤ L := by
  have hinj : Set.InjOn (fun x => (x + c) % p) ((Finset.range p).filter (fun x => (x + c) % p < L)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hx hy
    have h1 : x + c ≡ y + c [MOD p] := hxy
    have h2 : x ≡ y [MOD p] := Nat.ModEq.add_right_cancel' c h1
    unfold Nat.ModEq at h2
    rwa [Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at h2
  rw [← Finset.card_image_of_injOn hinj]
  calc _ ≤ (Finset.range L).card := by
        apply Finset.card_le_card
        intro z hz
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hz
        obtain ⟨x, ⟨_, hx⟩, rfl⟩ := hz
        exact Finset.mem_range.mpr hx
    _ = L := Finset.card_range L

-- line 208 at the café
-- Café project
theorem card_filter_unit_mod_lt_le (p u c L : ℕ) (hu : Nat.Coprime u p) :
    ((Finset.range p).filter (fun x => (u * x + c) % p < L)).card ≤ L := by
  have hinj : Set.InjOn (fun x => (u * x + c) % p) ((Finset.range p).filter (fun x => (u * x + c) % p < L)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hx hy
    have h1 : u * x + c ≡ u * y + c [MOD p] := hxy
    have h2 : u * x ≡ u * y [MOD p] := Nat.ModEq.add_right_cancel' c h1
    have h3 : x ≡ y [MOD p] := Nat.ModEq.cancel_left_of_coprime hu.symm h2
    unfold Nat.ModEq at h3
    rwa [Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at h3
  rw [← Finset.card_image_of_injOn hinj]
  calc _ ≤ (Finset.range L).card := by
        apply Finset.card_le_card
        intro z hz
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hz
        obtain ⟨x, ⟨_, hx⟩, rfl⟩ := hz
        exact Finset.mem_range.mpr hx
    _ = L := Finset.card_range L

-- line 209 at the café
-- Café project
theorem card_filter_and_le_min (s : Finset ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (L1 L2 : ℕ) (h1 : (s.filter P).card ≤ L1) (h2 : (s.filter Q).card ≤ L2) :
    (s.filter (fun x => P x ∧ Q x)).card ≤ min L1 L2 := by
  apply le_min
  · refine le_trans (Finset.card_le_card ?_) h1
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1⟩
  · refine le_trans (Finset.card_le_card ?_) h2
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.2⟩

-- line 213 at the café
-- Café project
theorem card_filter_unit_mod_Ico_le (p u c a b : ℕ) (hu : Nat.Coprime u p) :
    ((Finset.range p).filter (fun x => a ≤ (u * x + c) % p ∧ (u * x + c) % p < b)).card ≤ b - a := by
  have hinj : Set.InjOn (fun x => (u * x + c) % p)
      ((Finset.range p).filter (fun x => a ≤ (u * x + c) % p ∧ (u * x + c) % p < b)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hx hy
    have h1 : u * x + c ≡ u * y + c [MOD p] := hxy
    have h2 : u * x ≡ u * y [MOD p] := Nat.ModEq.add_right_cancel' c h1
    have h3 : x ≡ y [MOD p] := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.gcd_eq_one hu.symm) h2
    unfold Nat.ModEq at h3
    rwa [Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at h3
  rw [← Finset.card_image_of_injOn hinj]
  calc _ ≤ (Finset.Ico a b).card := by
        apply Finset.card_le_card
        intro z hz
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hz
        obtain ⟨x, ⟨_, hx1, hx2⟩, rfl⟩ := hz
        exact Finset.mem_Ico.mpr ⟨hx1, hx2⟩
    _ = b - a := Nat.card_Ico a b

-- line 226 at the café
-- Café project
theorem sum_ite_two_unit_windows_le (p u1 c1 L1 u2 c2 L2 : ℕ) (h1 : Nat.Coprime u1 p) (h2 : Nat.Coprime u2 p) :
    ∑ x ∈ Finset.range p, (if (u1 * x + c1) % p < L1 ∧ (u2 * x + c2) % p < L2 then 1 else 0) ≤ min L1 L2 := by
  have key : ∀ u c L : ℕ, Nat.Coprime u p →
      ((Finset.range p).filter (fun x => (u * x + c) % p < L)).card ≤ L := by
    intro u c L hu
    have := card_filter_unit_mod_Ico_le p u c 0 L hu
    simpa using this
  rw [← Finset.card_filter]
  exact card_filter_and_le_min _ _ _ L1 L2 (key u1 c1 L1 h1) (key u2 c2 L2 h2)

-- line 239 at the café
-- Café project
theorem sum_two_ite_unit_window_pairs_le (p u1 c1 L1 u2 c2 L2 v1 d1 K1 v2 d2 K2 : ℕ)
    (h1 : Nat.Coprime u1 p) (h2 : Nat.Coprime u2 p) (h3 : Nat.Coprime v1 p) (h4 : Nat.Coprime v2 p) :
    ∑ x ∈ Finset.range p, ((if (u1 * x + c1) % p < L1 ∧ (u2 * x + c2) % p < L2 then 1 else 0) +
      (if (v1 * x + d1) % p < K1 ∧ (v2 * x + d2) % p < K2 then 1 else 0)) ≤ min L1 L2 + min K1 K2 := by
  rw [Finset.sum_add_distrib]
  exact Nat.add_le_add (sum_ite_two_unit_windows_le p u1 c1 L1 u2 c2 L2 h1 h2)
    (sum_ite_two_unit_windows_le p v1 d1 K1 v2 d2 K2 h3 h4)

-- line 240 at the café
-- Café project
theorem sum_ite_two_unit_Ico_windows_le (p u1 c1 a1 b1 u2 c2 a2 b2 : ℕ) (h1 : Nat.Coprime u1 p) (h2 : Nat.Coprime u2 p) :
    ∑ x ∈ Finset.range p, (if (a1 ≤ (u1 * x + c1) % p ∧ (u1 * x + c1) % p < b1) ∧ (a2 ≤ (u2 * x + c2) % p ∧ (u2 * x + c2) % p < b2) then 1 else 0) ≤ min (b1 - a1) (b2 - a2) := by
  rw [← Finset.card_filter]
  exact card_filter_and_le_min _ _ _ (b1 - a1) (b2 - a2) (card_filter_unit_mod_Ico_le p u1 c1 a1 b1 h1) (card_filter_unit_mod_Ico_le p u2 c2 a2 b2 h2)

-- line 258 at the café
-- Café project
theorem card_filter_or_le_add {α : Type*} [DecidableEq α] (s : Finset α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] (A B : ℕ) (hP : (s.filter P).card ≤ A) (hQ : (s.filter Q).card ≤ B) :
    (s.filter (fun x => P x ∨ Q x)).card ≤ A + B := by
  rw [Finset.filter_or]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hP hQ)

-- line 274 at the café
-- Café project
theorem card_filter_range_Ico_le_min (p a b : ℕ) :
    ((Finset.range p).filter (fun x => a ≤ x ∧ x < b)).card ≤ min (b - a) (p - a) := by
  have h : (Finset.range p).filter (fun x => a ≤ x ∧ x < b) ⊆ Finset.Ico a (min b p) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [Finset.mem_Ico, lt_min_iff]
    exact ⟨hx.2.1, hx.2.2, hx.1⟩
  calc _ ≤ (Finset.Ico a (min b p)).card := Finset.card_le_card h
    _ = min b p - a := Nat.card_Ico _ _
    _ ≤ min (b - a) (p - a) := by omega

-- line 276 at the café
-- Café project
theorem card_filter_S4_window_le (p g D : ℕ) :
    ((Finset.range p).filter (fun x => g + D - p ≤ x ∧ x < g ∧ x < D)).card ≤ min D (p - D) := by
  calc _ ≤ (Finset.Ico (g + D - p) (min g D)).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_range] at hx
        simp only [Finset.mem_Ico, lt_min_iff]
        refine ⟨?_, ?_, ?_⟩ <;> omega
    _ = min g D - (g + D - p) := Nat.card_Ico _ _
    _ ≤ min D (p - D) := by
        simp only [min_def]
        split_ifs <;> omega

-- line 287 at the café
-- Café project
theorem card_filter_range_add_mod_eq (p c : ℕ) (hp : 0 < p) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range p).filter (fun x => P ((x + c) % p))).card = ((Finset.range p).filter P).card := by
  apply Finset.card_bij (fun x _ => (x + c) % p)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨Nat.mod_lt _ hp, hx.2⟩
  · intro x hx y hy h
    simp only [Finset.mem_filter, Finset.mem_range] at hx hy
    have h1 : x + c ≡ y + c [MOD p] := h
    have h' : x ≡ y [MOD p] := Nat.ModEq.add_right_cancel' c h1
    unfold Nat.ModEq at h'
    rwa [Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at h'
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy
    have hc : c % p < p := Nat.mod_lt _ hp
    have hd : c % p + p * (c / p) = c := Nat.mod_add_div c p
    have key : ((y + (p - c % p)) % p + c) % p = y := by
      rw [Nat.mod_add_mod]
      have e : y + (p - c % p) + c = y + p * (c / p + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy.1]
    refine ⟨(y + (p - c % p)) % p, ?_, key⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt _ hp, by rw [key]; exact hy.2⟩

-- line 289 at the café
-- Café project
theorem bz_S3_window_arith (p g t : ℕ) (hg : g ≤ p) (ht : t ≤ 2 * p) :
    (min g (t - p) - (g + t - 2 * p)) + (min p (g + t) - max g t) ≤
      (if t ≤ p then min t (p - t) else min (t - p) (2 * p - t)) := by
  simp only [min_def, max_def]
  split_ifs <;> omega

-- line 291 at the café
-- Café project
theorem s3_clip_le_branch_any (p g t : ℕ) :
    (min g (t - p) - (g + t - 2 * p)) + (min p (g + t) - max g t) ≤
      (if t ≤ p then min t (p - t) else min (t - p) (2 * p - t)) := by
  split_ifs <;> first | omega | (simp only [min_def, max_def]; split_ifs <;> omega)

-- line 368 at the café
-- Café project
theorem bzL_branch_collapse (p M m : ℕ) (hmM : m ≤ M) (hM : M < p) :
    (if M - m ≤ p then min (M - m) (p - (M - m)) else min (M - m - p) (2 * p - (M - m))) =
      min (M - m) (p - M + m) := by
  have h : p - (M - m) = p - M + m := by omega
  rw [if_pos (by omega), h]

-- line 381 at the café
-- Café project
theorem bzU_branch_target_form (p M m g : ℕ) :
    (min g (M + m - p) - (g + (M + m) - 2 * p)) + (min p (g + (M + m)) - max g (M + m)) ≤
      (if M + m ≤ p then min (M + m) (p - M - m) else min (M + m - p) (2 * p - M - m)) := by
  split_ifs <;> first | omega | (simp only [min_def, max_def]; split_ifs <;> omega)

-- line 385 at the café
-- Café project
theorem sum_two_indicators_eq_card_add_card (p : ℕ) (A B : ℕ → Prop) [DecidablePred A] [DecidablePred B] :
    ∑ x ∈ Finset.range p, ((if A x then 1 else 0) + (if B x then 1 else 0) : ℕ) =
      ((Finset.range p).filter A).card + ((Finset.range p).filter B).card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]

-- line 387 at the café
-- Café project
theorem branch_eq_tri_wave (p t : ℕ) (hp : 0 < p) (ht : t ≤ 2 * p) :
    (if t ≤ p then min t (p - t) else min (t - p) (2 * p - t)) = min (t % p) (p - t % p) := by
  rcases Nat.lt_or_ge t p with h | h
  · rw [Nat.mod_eq_of_lt h]
    split_ifs <;> omega
  · rcases Nat.lt_or_ge t (2 * p) with h3 | h3
    · have h2 : t % p = t - p := by
        rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      rw [h2]
      split_ifs <;> omega
    · have e : t = 2 * p := by omega
      subst e
      have h0 : (2 * p) % p = 0 := by simp
      rw [h0]
      split_ifs <;> omega

-- line 390 at the café
-- Café project
theorem branch_eq_tri_wave_lt_two (p t : ℕ) (hp : 0 < p) (ht : t < 2 * p) :
    (if t ≤ p then min t (p - t) else min (t - p) (2 * p - t)) = min (t % p) (p - t % p) := by
  split_ifs with h
  · rcases Nat.lt_or_ge t p with h1 | h1
    · rw [Nat.mod_eq_of_lt h1]
    · have e : t = p := by omega
      subst e
      rw [Nat.mod_self]
      simp
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have e : 2 * p - t = p - (t - p) := by omega
    rw [e]

-- line 392 at the café
-- Café project
theorem bzdega_closed_rhs_three_quarters (p M m : ℕ) (hmM : m ≤ M) (hM : M < p) :
    4 * (min m (p - M) + (if M + m ≤ p then min (M + m) (p - M - m) else min (M + m - p) (2 * p - M - m))) ≤ 3 * p ∧
    4 * (min m (p - M) + min (M - m) (p - M + m)) ≤ 3 * p := by
  constructor
  · split_ifs <;> simp only [min_def] <;> split_ifs <;> omega
  · simp only [min_def]
    split_ifs <;> omega

-- line 396 at the café
-- Café project
theorem bzU_clip_at_sum_target_form (p g M m : ℕ) :
    (min g (M + m - p) - (g + (M + m) - 2 * p)) + (min p (g + (M + m)) - max g (M + m)) ≤
      (if M + m ≤ p then min (M + m) (p - M - m) else min (M + m - p) (2 * p - M - m)) := by
  have h := s3_clip_le_branch_any p g (M + m)
  rw [show p - M - m = p - (M + m) by omega, show 2 * p - M - m = 2 * p - (M + m) by omega]
  exact h
