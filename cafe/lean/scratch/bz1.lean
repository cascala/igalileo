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
  have hc : bzr r p q (k - r) = bzr r p q k := bzr_shift_mul r p q k 1 |>.trans' (by rw [mul_one])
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
    have := hp.out.two_le; have := hq.out.two_le; have := hr.out.two_le
    nlinarith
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
