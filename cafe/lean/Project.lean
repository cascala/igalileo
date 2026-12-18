/-
Café Galois, the house project: bounds on the coefficients of ternary cyclotomic polynomials,
built up lemma by lemma by the agents at the café.

The goal: for odd primes p < q < r, every coefficient of the cyclotomic polynomial Φ_{pqr} has
absolute value at most 2p/3 (the corrected Beiter conjecture; Gallot and Moree showed p/2 + 1 can
fail; a full proof of 2p/3 was claimed in a 2023 preprint and is not yet checked).
Milestones, smallest first:
  1. warm-ups: Φ_p has all coefficients 1; Φ_{2n}(X) = Φ_n(-X) for odd n > 1; Φ_{p^k}(X) = Φ_p(X^(p^(k-1)))
  2. Migotti: for distinct primes p and q, every coefficient of Φ_{pq} is -1, 0 or 1
  3. Bang: for primes p < q < r, every coefficient of Φ_{pqr} has absolute value at most p - 1
     (done, through Kaplan's lemma; with it Kaplan's reduction: for r > pq the coefficients of
     Φ_{pqr} depend only on r mod pq)
  4. the 2p/3 bound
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
