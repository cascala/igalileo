-- Café project
open Polynomial

/-! The 2p/3 bound for p = 7. Bzdęga's bound gives 4 except in three residue classes, where it
gives 5. There a coefficient ±5 would force five of the seven terms of Bloom's formula to be
extreme at once; reading each condition on the residue b of k modulo q gives linear inequalities
that contradict each other. -/

noncomputable def bzE (p q r n i : ℕ) : ℤ :=
  bzs p q r ((n : ℤ) - i) - bzs p q r ((n : ℤ) - i - q) - bzs p q r ((n : ℤ) - i - r) +
    bzs p q r ((n : ℤ) - i - q - r)

theorem bloomE (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (n : ℕ) (hn : n < p * q * r) :
    (cyclotomic (p * q * r) ℤ).coeff n = ∑ i ∈ Finset.range p, bzE p q r n i := by
  rw [bloom p q r hpq hqr hpr n hn]
  rfl

/-- What the equation a·qr + b·rp + c·pq = k + F·pqr says about b alone. -/
theorem bzTb (p q r : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (k : ℤ) :
    ((p : ℤ) * bzr q r p k ≤ ((p : ℤ) * bzF p q r k - bzr p q r k) * q + k / (r : ℤ)) ∧
    (((p : ℤ) * bzF p q r k - bzr p q r k - p) * q + k / (r : ℤ) + 1 ≤ (p : ℤ) * bzr q r p k) ∧
    (bzi r p ≤ bzr r p q k → (p : ℤ) * bzr q r p k ≤
      ((p : ℤ) * bzF p q r k - bzr p q r k - (p - bzi p r)) * q + k / (r : ℤ)) ∧
    (bzr r p q k < bzi r p → ((p : ℤ) * bzF p q r k - bzr p q r k - (p - bzi p r)) * q +
      k / (r : ℤ) ≤ (p : ℤ) * bzr q r p k) := by
  have hT := bzF_spec p q r hpq hqr hpr k
  unfold bzT at hT
  have hr0 : (0 : ℤ) < r := by exact_mod_cast hr.out.pos
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.out.pos
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hp.out.pos
  have hpq0 : (0 : ℤ) < (p : ℤ) * q := mul_pos hp0 hq0
  have lc : (bzr r p q k : ℤ) + 1 ≤ r := by exact_mod_cast bzr_lt r p q k
  have c0 : (0 : ℤ) ≤ bzr r p q k := by positivity
  have pair := bzi_pair p r hpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : ((p : ℤ) * bzr q r p k - ((p : ℤ) * bzF p q r k - bzr p q r k) * q) * r =
        k - (bzr r p q k : ℤ) * (p * q) := by linear_combination hT
    have h0 : (0 : ℤ) ≤ (bzr r p q k : ℤ) * (p * q) := by positivity
    have := Int.le_ediv_of_mul_le hr0 (show ((p : ℤ) * bzr q r p k -
      ((p : ℤ) * bzF p q r k - bzr p q r k) * q) * r ≤ k by rw [e]; linarith)
    linarith
  · have e : ((p : ℤ) * bzr q r p k - ((p : ℤ) * bzF p q r k - bzr p q r k - p) * q) * r =
        k + (p * q) * ((r : ℤ) - bzr r p q k) := by linear_combination hT
    have h0 : (0 : ℤ) < (p * q) * ((r : ℤ) - bzr r p q k) := mul_pos hpq0 (by linarith)
    have := Int.ediv_lt_of_lt_mul hr0 (show k < ((p : ℤ) * bzr q r p k -
      ((p : ℤ) * bzF p q r k - bzr p q r k - p) * q) * r by rw [e]; linarith)
    linarith
  · intro hc
    have hc' : (bzi r p : ℤ) ≤ bzr r p q k := by exact_mod_cast hc
    have e : ((p : ℤ) * bzr q r p k - ((p : ℤ) * bzF p q r k - bzr p q r k - (p - bzi p r)) * q) * r =
        k - q * ((bzr r p q k : ℤ) * p - ((p : ℤ) - bzi p r) * r) := by linear_combination hT
    have h1 : (bzi r p : ℤ) * p ≤ (bzr r p q k : ℤ) * p := mul_le_mul_of_nonneg_right hc' hp0.le
    have h0 : (0 : ℤ) ≤ q * ((bzr r p q k : ℤ) * p - ((p : ℤ) - bzi p r) * r) :=
      mul_nonneg hq0.le (by linarith)
    have := Int.le_ediv_of_mul_le hr0 (show ((p : ℤ) * bzr q r p k -
      ((p : ℤ) * bzF p q r k - bzr p q r k - (p - bzi p r)) * q) * r ≤ k by rw [e]; linarith)
    linarith
  · intro hc
    have hc' : (bzr r p q k : ℤ) + 1 ≤ bzi r p := by exact_mod_cast hc
    have e : ((p : ℤ) * bzr q r p k - ((p : ℤ) * bzF p q r k - bzr p q r k - (p - bzi p r)) * q) * r =
        k - q * ((bzr r p q k : ℤ) * p - ((p : ℤ) - bzi p r) * r) := by linear_combination hT
    have h1 : ((bzr r p q k : ℤ) + 1) * p ≤ (bzi r p : ℤ) * p := mul_le_mul_of_nonneg_right hc' hp0.le
    have h0 : q * ((bzr r p q k : ℤ) * p - ((p : ℤ) - bzi p r) * r) ≤ 0 :=
      by nlinarith
    have := Int.ediv_le_of_le_mul hr0 (show k ≤ ((p : ℤ) * bzr q r p k -
      ((p : ℤ) * bzF p q r k - bzr p q r k - (p - bzi p r)) * q) * r by rw [e]; linarith)
    linarith

/-- The same for k - q, which has the same b. -/
theorem bzTb_q (p q r : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (k : ℤ) :
    ((p : ℤ) * bzr q r p k ≤
      ((p : ℤ) * bzF p q r (k - q) - bzr p q r (k - q)) * q + k / (r : ℤ)) ∧
    (((p : ℤ) * bzF p q r (k - q) - bzr p q r (k - q) - p) * q + k / (r : ℤ) + 1 ≤
      (p : ℤ) * bzr q r p k) := by
  have hT := bzF_spec p q r hpq hqr hpr (k - q)
  unfold bzT at hT
  have hb : bzr q r p (k - q) = bzr q r p k := by
    have := bzr_shift_mul q r p k 1
    rwa [mul_one] at this
  rw [hb] at hT
  have hr0 : (0 : ℤ) < r := by exact_mod_cast hr.out.pos
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.out.pos
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
  have lc : (bzr r p q (k - q) : ℤ) + 1 ≤ r := by exact_mod_cast bzr_lt r p q (k - q)
  have c0 : (0 : ℤ) ≤ bzr r p q (k - q) := by positivity
  constructor
  · have e : ((p : ℤ) * bzr q r p k - ((p : ℤ) * bzF p q r (k - q) - bzr p q r (k - q)) * q) * r =
        k - q - (bzr r p q (k - q) : ℤ) * (p * q) := by linear_combination hT
    have h0 : (0 : ℤ) ≤ (bzr r p q (k - q) : ℤ) * (p * q) := by positivity
    have := Int.le_ediv_of_mul_le hr0 (show ((p : ℤ) * bzr q r p k -
      ((p : ℤ) * bzF p q r (k - q) - bzr p q r (k - q)) * q) * r ≤ k by rw [e]; linarith)
    linarith
  · have e : ((p : ℤ) * bzr q r p k -
        ((p : ℤ) * bzF p q r (k - q) - bzr p q r (k - q) - p) * q) * r =
        k - q + (p * q) * ((r : ℤ) - bzr r p q (k - q)) := by linear_combination hT
    have h1 : (1 : ℤ) ≤ (r : ℤ) - bzr r p q (k - q) := by linarith
    have h2 : (2 : ℤ) * q ≤ (p : ℤ) * q := mul_le_mul_of_nonneg_right hp2 hq0.le
    have h0 : (p : ℤ) * q * 1 ≤ (p * q) * ((r : ℤ) - bzr r p q (k - q)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have := Int.ediv_lt_of_lt_mul hr0 (show k < ((p : ℤ) * bzr q r p k -
      ((p : ℤ) * bzF p q r (k - q) - bzr p q r (k - q) - p) * q) * r by rw [e]; linarith)
    linarith

/-- Everything one term of the window says about b, for p = 7. -/
def BzPos (sq sr ri q a F X Y b η : ℤ) : Prop :=
  0 ≤ b ∧ b < q ∧
  7 * b ≤ (7 * F - a) * q + η ∧ (7 * F - a - 7) * q + η + 1 ≤ 7 * b ∧
  (X = 1 ∨ 7 * b ≤ (7 * F - a - sr) * q + η) ∧ (X = 0 ∨ (7 * F - a - sr) * q + η ≤ 7 * b) ∧
  ((Y = 1 ∧ 7 * b ≤ sq * q) ∨ (Y = 0 ∧ sq * q + 1 ≤ 7 * b)) ∧
  ((a < ri ∧ 7 * b ≤ (7 * (F + X) - (a + 7 - ri)) * q + η ∧
      (7 * (F + X) - (a + 7 - ri) - 7) * q + η + 1 ≤ 7 * b) ∨
    (ri ≤ a ∧ 7 * b ≤ (7 * (F + X - 1) - (a - ri)) * q + η ∧
      (7 * (F + X - 1) - (a - ri) - 7) * q + η + 1 ≤ 7 * b))

/-- How b and ⌊k/r⌋ move from k to k - 1. -/
def BzLink (q s b b' η η' : ℤ) : Prop :=
  ((b < s ∧ b' = b + q - s) ∨ (s ≤ b ∧ b' = b - s)) ∧ η' ≤ η

theorem bz7_pos (q r : ℕ) [hq : Fact q.Prime] [hr : Fact r.Prime] [h7 : Fact (Nat.Prime 7)]
    (h7q : 7 ≠ q) (hqr : q ≠ r) (h7r : 7 ≠ r) (sq sr ri : ℤ) (hsq : sq = 7 - bzi 7 q)
    (hsr : sr = 7 - bzi 7 r) (hri : ri = bzi 7 r) (k : ℤ) :
    BzPos sq sr ri q (bzr 7 q r k) (bzF 7 q r k)
      (if bzr r 7 q k < bzi r 7 then 1 else 0) (if bzr q r 7 k < bzi q 7 then 1 else 0)
      (bzr q r 7 k) (k / (r : ℤ)) := by
  subst hsq hsr hri
  obtain ⟨t1, t2, t3, t4⟩ := bzTb 7 q r h7q hqr h7r k
  obtain ⟨u1, u2⟩ := bzTb_q 7 q r h7q hqr h7r k
  simp only [Nat.cast_ofNat] at t1 t2 t3 t4 u1 u2
  have hb := bzr_lt q r 7 k
  have pair := bzi_pair 7 q h7q
  simp only [Nat.cast_ofNat] at pair
  have ha1 := bzr_sub_q 7 q r (prime_ndvd 7 q h7q) (prime_ndvd 7 r h7r) k
  have hF1 := bzF_sub_q 7 q r h7q hqr h7r k
  have il := bzi_lt 7 r
  have al := bzr_lt 7 q r k
  unfold BzPos
  refine ⟨by positivity, by exact_mod_cast hb, t1, t2, ?_, ?_, ?_, ?_⟩
  · by_cases hc : bzr r 7 q k < bzi r 7
    · left; rw [if_pos hc]
    · right; exact t3 (not_lt.mp hc)
  · by_cases hc : bzr r 7 q k < bzi r 7
    · right; exact t4 hc
    · left; rw [if_neg hc]
  · by_cases hc : bzr q r 7 k < bzi q 7
    · left
      refine ⟨by rw [if_pos hc], ?_⟩
      have hc' : (bzr q r 7 k : ℤ) + 1 ≤ bzi q 7 := by exact_mod_cast hc
      linarith
    · right
      refine ⟨by rw [if_neg hc], ?_⟩
      have hc' : (bzi q 7 : ℤ) ≤ bzr q r 7 k := by exact_mod_cast not_lt.mp hc
      linarith
  · by_cases h : bzr 7 q r k < bzi 7 r
    · left
      have e1 : (bzr 7 q r (k - q) : ℤ) = (bzr 7 q r k : ℤ) + 7 - bzi 7 r := by
        rw [ha1, if_pos h, Nat.cast_sub (show bzi 7 r ≤ bzr 7 q r k + 7 by omega)]
        push_cast
        ring
      have e2 : bzF 7 q r (k - q) = bzF 7 q r k +
          (if bzr r 7 q k < bzi r 7 then 1 else 0) := by
        rw [hF1, if_pos h]
        ring
      rw [e1, e2] at u1 u2
      exact ⟨by exact_mod_cast h, u1, u2⟩
    · right
      have e1 : (bzr 7 q r (k - q) : ℤ) = (bzr 7 q r k : ℤ) - bzi 7 r := by
        rw [ha1, if_neg h, Nat.cast_sub (show bzi 7 r ≤ bzr 7 q r k by omega)]
      have e2 : bzF 7 q r (k - q) = bzF 7 q r k +
          (if bzr r 7 q k < bzi r 7 then 1 else 0) - 1 := by
        rw [hF1, if_neg h]
        ring
      rw [e1, e2] at u1 u2
      exact ⟨by exact_mod_cast not_lt.mp h, u1, u2⟩

theorem bz7_link (q r : ℕ) [hq : Fact q.Prime] [hr : Fact r.Prime] (h7q : 7 ≠ q) (hqr : q ≠ r)
    (n i j : ℕ) (hj : j = i + 1) :
    BzLink q (bzr q r 7 1) (bzr q r 7 ((n : ℤ) - i)) (bzr q r 7 ((n : ℤ) - j))
      (((n : ℤ) - i) / (r : ℤ)) (((n : ℤ) - j) / (r : ℤ)) := by
  subst hj
  have hr0 : (0 : ℤ) < r := by exact_mod_cast hr.out.pos
  have e : (n : ℤ) - ((i + 1 : ℕ) : ℤ) = (n : ℤ) - i - (1 : ℤ) := by push_cast; ring
  rw [e]
  have h := bzr_sub q r 7 (prime_ndvd q r hqr) (fun hd => h7q
      ((Nat.prime_dvd_prime_iff_eq hq.out (by norm_num)).mp hd).symm) ((n : ℤ) - i) 1
    (bzr q r 7 1) (bzr_lt q r 7 1)
    (bzr_spec q r 7 (prime_ndvd q r hqr) (fun hd => h7q
      ((Nat.prime_dvd_prime_iff_eq hq.out (by norm_num)).mp hd).symm) 1)
  have hb := bzr_lt q r 7 ((n : ℤ) - i)
  have hs := bzr_lt q r 7 1
  refine ⟨?_, Int.ediv_le_ediv hr0 (by linarith)⟩
  by_cases hc : bzr q r 7 ((n : ℤ) - i) < bzr q r 7 1
  · left
    refine ⟨by exact_mod_cast hc, ?_⟩
    rw [h, if_pos hc, Nat.cast_sub (show bzr q r 7 1 ≤ bzr q r 7 ((n : ℤ) - i) + q by omega)]
    push_cast
    ring
  · right
    refine ⟨by exact_mod_cast not_lt.mp hc, ?_⟩
    rw [h, if_neg hc, Nat.cast_sub (show bzr q r 7 1 ≤ bzr q r 7 ((n : ℤ) - i) by omega)]

theorem bz7_eta (r : ℕ) (hr : 11 ≤ r) (n : ℕ) :
    ((n : ℤ) - (0 : ℕ)) / (r : ℤ) ≤ ((n : ℤ) - (6 : ℕ)) / (r : ℤ) + 1 := by
  have hr0 : (0 : ℤ) < r := by omega
  have hr1 : (r : ℤ) ≠ 0 := by omega
  have h := Int.add_mul_ediv_right ((n : ℤ) - (6 : ℕ)) 1 hr1
  rw [← h]
  apply Int.ediv_le_ediv hr0
  push_cast
  omega

theorem bz7_astep (q r : ℕ) [hq : Fact q.Prime] [hr : Fact r.Prime] [h7 : Fact (Nat.Prime 7)]
    (h7q : 7 ≠ q) (h7r : 7 ≠ r) (w : ℕ) (hw7 : w < 7)
    (hw : (w : ZMod 7) * ((q * r : ℕ) : ZMod 7) = 1) (wz : ℤ) (hwz : wz = w) (n i j : ℕ)
    (hj : j = i + 1) :
    (bzr 7 q r ((n : ℤ) - j) : ℤ) = if (bzr 7 q r ((n : ℤ) - i) : ℤ) < wz
      then (bzr 7 q r ((n : ℤ) - i) : ℤ) + (7 - wz) else (bzr 7 q r ((n : ℤ) - i) : ℤ) - wz := by
  subst hj hwz
  have e : (n : ℤ) - ((i + 1 : ℕ) : ℤ) = (n : ℤ) - i - (1 : ℤ) := by push_cast; ring
  rw [e]
  have h := bzr_sub 7 q r (prime_ndvd 7 q h7q) (prime_ndvd 7 r h7r) ((n : ℤ) - i) 1 w hw7
    (by rw [hw]; simp)
  have ha := bzr_lt 7 q r ((n : ℤ) - i)
  by_cases hc : bzr 7 q r ((n : ℤ) - i) < w
  · rw [h, if_pos hc, if_pos (by exact_mod_cast hc),
      Nat.cast_sub (show w ≤ bzr 7 q r ((n : ℤ) - i) + 7 by omega)]
    push_cast
    ring
  · rw [h, if_neg hc, if_neg (by exact_mod_cast hc),
      Nat.cast_sub (show w ≤ bzr 7 q r ((n : ℤ) - i) by omega)]

theorem bz7_big (q : ℕ) (hq : q.Prime) [Fact (Nat.Prime 7)] (h7 : 7 ≠ q)
    (h : bzi 7 q = 2 ∨ bzi 7 q = 5) : q = 3 ∨ 11 ≤ q := by
  by_contra hc
  push_neg at hc
  obtain ⟨h3, h11⟩ := hc
  have hnd : ¬ 7 ∣ q := fun hd => h7 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp hd)
  have s : bzi 7 q * q % 7 = 1 % 7 :=
    (ZMod.natCast_eq_natCast_iff (bzi 7 q * q) 1 7).mp (by
      push_cast
      exact bzi_spec 7 q hnd)
  rcases h with h | h <;> rw [h] at s <;> interval_cases q <;>
    first
    | omega
    | (exfalso; revert hq; norm_num; done)
