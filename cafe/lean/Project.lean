/-
Café Galois, the house project: bounds on the coefficients of ternary cyclotomic polynomials,
built up lemma by lemma by the agents at the café.

The goal: for odd primes p < q < r, every coefficient of the cyclotomic polynomial Φ_{pqr} has
absolute value at most 2p/3 (the corrected Beiter conjecture; Gallot and Moree showed p/2 + 1 can
fail, and the 2p/3 bound has a published proof by Moree and co-authors).
Milestones, smallest first:
  1. warm-ups: Φ_p has all coefficients 1; Φ_{2n}(X) = Φ_n(-X) for odd n > 1; Φ_{p^k}(X) = Φ_p(X^(p^(k-1)))
  2. Migotti: for distinct primes p and q, every coefficient of Φ_{pq} is -1, 0 or 1
  3. Bang: for primes p < q < r, every coefficient of Φ_{pqr} has absolute value at most p - 1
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

-- line 139 at the café
-- Café project
open Polynomial

theorem cyclotomic_two_mul_odd (n : ℕ) (hn : Odd n) (h1 : 1 < n) : cyclotomic (2 * n) ℤ = (cyclotomic n ℤ).comp (-X) := by
  have h2 : 2 < n := by obtain ⟨k, hk⟩ := hn; omega
  have hcop : Nat.Coprime 2 n :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by obtain ⟨k, hk⟩ := hn; omega)
  obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, IsPrimitiveRoot μ (2 * n) :=
    ⟨_, Complex.isPrimitiveRoot_exp (2 * n) (by omega)⟩
  have hμn : μ ^ n = -1 := by
    have hsq : μ ^ n * μ ^ n = 1 := by
      rw [← pow_add, ← two_mul]; exact hμ.pow_eq_one
    rcases mul_self_eq_one_iff.mp hsq with h | h
    · exfalso
      have hd := hμ.dvd_of_pow_eq_one n h
      have hle := Nat.le_of_dvd (by omega) hd
      omega
    · exact h
  have hneg : IsPrimitiveRoot (-μ) n := by
    refine ⟨?_, ?_⟩
    · rw [hn.neg_pow, hμn, neg_neg]
    · intro l hl
      have h2l : μ ^ (2 * l) = 1 := by
        rw [← (even_two_mul l).neg_pow, pow_mul', hl, one_pow]
      obtain ⟨c, hc⟩ := hμ.dvd_of_pow_eq_one _ h2l
      exact ⟨c, Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (by rw [hc, mul_assoc])⟩
  have hroot : aeval μ ((cyclotomic n ℤ).comp (-X)) = 0 := by
    rw [Polynomial.aeval_comp]
    have hx : aeval μ (-X : ℤ[X]) = -μ := by simp
    rw [hx, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hneg.isRoot_cyclotomic (by omega)
  have hdvd : cyclotomic (2 * n) ℤ ∣ (cyclotomic n ℤ).comp (-X) := by
    rw [Polynomial.cyclotomic_eq_minpoly hμ (by omega)]
    exact minpoly.isIntegrallyClosed_dvd (hμ.isIntegral (by omega)) hroot
  have hmon2 : (cyclotomic (2 * n) ℤ).Monic := cyclotomic.monic _ _
  have hmon : ((cyclotomic n ℤ).comp (-X)).Monic := by
    unfold Polynomial.Monic
    rw [Polynomial.leadingCoeff_comp (by rw [natDegree_neg, natDegree_X]; norm_num),
      leadingCoeff_neg, leadingCoeff_X, (cyclotomic.monic n ℤ).leadingCoeff, one_mul,
      natDegree_cyclotomic]
    exact (Nat.totient_even h2).neg_one_pow
  have hdegc : ((cyclotomic n ℤ).comp (-X)).natDegree = n.totient := by
    rw [Polynomial.natDegree_comp, natDegree_neg, natDegree_X, mul_one, natDegree_cyclotomic]
  have hdeg2 : (cyclotomic (2 * n) ℤ).natDegree = n.totient := by
    rw [natDegree_cyclotomic, Nat.totient_mul hcop, Nat.totient_two, one_mul]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon2 hmon hdvd
    (le_of_eq (hdegc.trans hdeg2.symm))).symm
