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
