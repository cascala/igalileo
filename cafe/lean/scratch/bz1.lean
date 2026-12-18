-- Café project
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
    rw [X_dvd_iff, coeff_sub, hD0, coeff_one_zero, sub_self]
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
