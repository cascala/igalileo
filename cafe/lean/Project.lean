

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
