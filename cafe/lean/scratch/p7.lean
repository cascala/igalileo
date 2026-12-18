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
def BzPos (sq sr ri q a F X Y b η a1 F1 : ℤ) : Prop :=
  0 ≤ b ∧ b < q ∧
  7 * b ≤ (7 * F - a) * q + η ∧ (7 * F - a - 7) * q + η + 1 ≤ 7 * b ∧
  (X = 1 ∨ 7 * b ≤ (7 * F - a - sr) * q + η) ∧ (X = 0 ∨ (7 * F - a - sr) * q + η ≤ 7 * b) ∧
  ((Y = 1 ∧ 7 * b ≤ sq * q) ∨ (Y = 0 ∧ sq * q + 1 ≤ 7 * b)) ∧
  ((a < ri ∧ a1 = a + 7 - ri ∧ F1 = F + X) ∨ (ri ≤ a ∧ a1 = a - ri ∧ F1 = F + X - 1)) ∧
  7 * b ≤ (7 * F1 - a1) * q + η ∧ (7 * F1 - a1 - 7) * q + η + 1 ≤ 7 * b

/-- How b and ⌊k/r⌋ move from k to k - 1. -/
def BzLink (q s b b' η η' : ℤ) : Prop :=
  ((b < s ∧ b' = b + q - s) ∨ (s ≤ b ∧ b' = b - s)) ∧ η' ≤ η

theorem bz7_pos (q r : ℕ) [hq : Fact q.Prime] [hr : Fact r.Prime] [h7 : Fact (Nat.Prime 7)]
    (h7q : 7 ≠ q) (hqr : q ≠ r) (h7r : 7 ≠ r) (sq sr ri : ℤ) (hsq : sq = 7 - bzi 7 q)
    (hsr : sr = 7 - bzi 7 r) (hri : ri = bzi 7 r) (k : ℤ) :
    BzPos sq sr ri q (bzr 7 q r k) (bzF 7 q r k)
      (if bzr r 7 q k < bzi r 7 then 1 else 0) (if bzr q r 7 k < bzi q 7 then 1 else 0)
      (bzr q r 7 k) (k / (r : ℤ)) (bzr 7 q r (k - q)) (bzF 7 q r (k - q)) := by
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
  refine ⟨by positivity, by exact_mod_cast hb, t1, t2, ?_, ?_, ?_, ?_, u1, u2⟩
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
      refine ⟨by exact_mod_cast h, ?_, ?_⟩
      · rw [ha1, if_pos h, Nat.cast_sub (show bzi 7 r ≤ bzr 7 q r k + 7 by omega)]
        push_cast
        ring
      · rw [hF1, if_pos h]
        ring
    · right
      refine ⟨by exact_mod_cast not_lt.mp h, ?_, ?_⟩
      · rw [ha1, if_neg h, Nat.cast_sub (show bzi 7 r ≤ bzr 7 q r k by omega)]
      · rw [hF1, if_neg h]
        ring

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
  have spec : ¬ 7 ∣ q → ((bzi 7 q : ℕ) : ZMod 7) * q = 1 := bzi_spec 7 q
  interval_cases q
  all_goals first
    | omega
    | (exfalso; revert hq; norm_num; done)
    | (have s := spec (by norm_num)
       rcases h with h | h <;> rw [h] at s <;> revert s <;> decide)

set_option maxHeartbeats 4000000 in
theorem bz7_loc_22 (qi ri g a0 a1 a2 a3 : ℕ) (F0 F1 F2 F3 X Y e : ℤ) (hqi : qi = 2) (hri : ri = 2)
    (ha0 : a0 < 7) (hg : g < 7)
    (hX : X = 0 ∨ X = 1) (hY : Y = 0 ∨ Y = 1)
    (ha1 : a1 = if a0 < ri then a0 + 7 - ri else a0 - ri)
    (ha2 : a2 = if a0 < qi then a0 + 7 - qi else a0 - qi)
    (ha3 : a3 = if a1 < qi then a1 + 7 - qi else a1 - qi)
    (hF1 : F1 = F0 + ((if a0 < ri then 1 else 0) + X - 1))
    (hF2 : F2 = F0 + ((if a0 < qi then 1 else 0) + Y - 1))
    (hF3 : F3 = F1 + ((if a1 < qi then 1 else 0) + Y - 1))
    (r0 : 0 ≤ F0 ∧ F0 ≤ 2) (r1 : 0 ≤ F1 ∧ F1 ≤ 2) (r2 : 0 ≤ F2 ∧ F2 ≤ 2) (r3 : 0 ≤ F3 ∧ F3 ≤ 2)
    (z0 : F0 ≠ 0 ∨ a0 ≤ g) (z1 : F1 ≠ 0 ∨ a1 ≤ g) (z2 : F2 ≠ 0 ∨ a2 ≤ g) (z3 : F3 ≠ 0 ∨ a3 ≤ g)
    (w0 : F0 ≠ 2 ∨ g < a0) (w1 : F1 ≠ 2 ∨ g < a1) (w2 : F2 ≠ 2 ∨ g < a2) (w3 : F3 ≠ 2 ∨ g < a3)
    (he : e = (if F0 = 0 then 1 else 0) - (if F1 = 0 then 1 else 0) - (if F2 = 0 then 1 else 0) +
      (if F3 = 0 then 1 else 0)) :
    e ≤ 1 ∧ (e ≤ 0 ∨
      ((a0 : ℤ) = 0 ∧ F0 = 0 ∧ X = 0 ∧ Y = 1 ∧ 5 ≤ (g : ℤ) ∧ (g : ℤ) ≤ 6) ∨
      ((a0 : ℤ) = 0 ∧ F0 = 0 ∧ X = 1 ∧ Y = 0 ∧ 5 ≤ (g : ℤ) ∧ (g : ℤ) ≤ 6) ∨
      ((a0 : ℤ) = 0 ∧ F0 = 0 ∧ X = 1 ∧ Y = 1 ∧ 0 ≤ (g : ℤ) ∧ (g : ℤ) ≤ 6) ∨
      ((a0 : ℤ) = 0 ∧ F0 = 1 ∧ X = 0 ∧ Y = 0 ∧ 3 ≤ (g : ℤ) ∧ (g : ℤ) ≤ 6) ∨
      ((a0 : ℤ) = 1 ∧ F0 = 0 ∧ X = 0 ∧ Y = 1 ∧ 6 ≤ (g : ℤ) ∧ (g : ℤ) ≤ 6) ∨
      ((a0 : ℤ) = 1 ∧ F0 = 0 ∧ X = 1 ∧ Y = 0 ∧ 6 ≤ (g : ℤ) ∧ (g : ℤ) ≤ 6) ∨
      ((a0 : ℤ) = 1 ∧ F0 = 0 ∧ X = 1 ∧ Y = 1 ∧ 1 ≤ (g : ℤ) ∧ (g : ℤ) ≤ 6) ∨
      ((a0 : ℤ) = 1 ∧ F0 = 1 ∧ X = 0 ∧ Y = 0 ∧ 4 ≤ (g : ℤ) ∧ (g : ℤ) ≤ 6) ∨
      ((a0 : ℤ) = 4 ∧ F0 = 2 ∧ X = 0 ∧ Y = 0 ∧ 0 ≤ (g : ℤ) ∧ (g : ℤ) ≤ 3) ∨
      ((a0 : ℤ) = 5 ∧ F0 = 2 ∧ X = 0 ∧ Y = 0 ∧ 1 ≤ (g : ℤ) ∧ (g : ℤ) ≤ 4) ∨
      ((a0 : ℤ) = 6 ∧ F0 = 2 ∧ X = 0 ∧ Y = 0 ∧ 2 ≤ (g : ℤ) ∧ (g : ℤ) ≤ 5)) := by
  subst hqi hri
  have hF0 : F0 = 0 ∨ F0 = 1 ∨ F0 = 2 := by omega
  split_ifs at ha1 ha2 ha3 hF1 hF2 hF3 <;>
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;>
    rcases hF0 with rfl | rfl | rfl <;>
    subst hF1 hF2 hF3 <;>
    norm_num at he <;> omega

set_option maxHeartbeats 40000000 in
theorem bz7_win_22 {q s g a0 a1 a2 a3 a4 a5 a6 F0 F1 F2 F3 F4 F5 F6 X0 X1 X2 X3 X4 X5 X6 Y0 Y1 Y2 Y3 Y4 Y5 Y6 b0 b1 b2 b3 b4 b5 b6 n0 n1 n2 n3 n4 n5 n6 c0 c1 c2 c3 c4 c5 c6 G0 G1 G2 G3 G4 G5 G6 e0 e1 e2 e3 e4 e5 e6 : ℤ}
    (hq : 11 ≤ q) (hs0 : 0 ≤ s) (hsq : s < q) (ha0 : 0 ≤ a0) (ha0' : a0 < 7)
    (hs1 : a1 = if a0 < 4 then a0 + (7 - 4) else a0 - 4)
    (hs2 : a2 = if a1 < 4 then a1 + (7 - 4) else a1 - 4)
    (hs3 : a3 = if a2 < 4 then a2 + (7 - 4) else a2 - 4)
    (hs4 : a4 = if a3 < 4 then a3 + (7 - 4) else a3 - 4)
    (hs5 : a5 = if a4 < 4 then a4 + (7 - 4) else a4 - 4)
    (hs6 : a6 = if a5 < 4 then a5 + (7 - 4) else a5 - 4)
    (hp0 : BzPos 5 5 2 q a0 F0 X0 Y0 b0 n0 c0 G0)
    (hp1 : BzPos 5 5 2 q a1 F1 X1 Y1 b1 n1 c1 G1)
    (hp2 : BzPos 5 5 2 q a2 F2 X2 Y2 b2 n2 c2 G2)
    (hp3 : BzPos 5 5 2 q a3 F3 X3 Y3 b3 n3 c3 G3)
    (hp4 : BzPos 5 5 2 q a4 F4 X4 Y4 b4 n4 c4 G4)
    (hp5 : BzPos 5 5 2 q a5 F5 X5 Y5 b5 n5 c5 G5)
    (hp6 : BzPos 5 5 2 q a6 F6 X6 Y6 b6 n6 c6 G6)
    (hl1 : BzLink q s b0 b1 n0 n1)
    (hl2 : BzLink q s b1 b2 n1 n2)
    (hl3 : BzLink q s b2 b3 n2 n3)
    (hl4 : BzLink q s b3 b4 n3 n4)
    (hl5 : BzLink q s b4 b5 n4 n5)
    (hl6 : BzLink q s b5 b6 n5 n6)
    (hb0 : e0 ≤ 1)
    (hb1 : e1 ≤ 1)
    (hb2 : e2 ≤ 1)
    (hb3 : e3 ≤ 1)
    (hb4 : e4 ≤ 1)
    (hb5 : e5 ≤ 1)
    (hb6 : e6 ≤ 1)
    (ho0 : e0 ≤ 0 ∨
      (a0 = 0 ∧ F0 = 0 ∧ X0 = 0 ∧ Y0 = 1 ∧ 5 ≤ g ∧ g ≤ 6) ∨
      (a0 = 0 ∧ F0 = 0 ∧ X0 = 1 ∧ Y0 = 0 ∧ 5 ≤ g ∧ g ≤ 6) ∨
      (a0 = 0 ∧ F0 = 0 ∧ X0 = 1 ∧ Y0 = 1 ∧ 0 ≤ g ∧ g ≤ 6) ∨
      (a0 = 0 ∧ F0 = 1 ∧ X0 = 0 ∧ Y0 = 0 ∧ 3 ≤ g ∧ g ≤ 6) ∨
      (a0 = 1 ∧ F0 = 0 ∧ X0 = 0 ∧ Y0 = 1 ∧ 6 ≤ g ∧ g ≤ 6) ∨
      (a0 = 1 ∧ F0 = 0 ∧ X0 = 1 ∧ Y0 = 0 ∧ 6 ≤ g ∧ g ≤ 6) ∨
      (a0 = 1 ∧ F0 = 0 ∧ X0 = 1 ∧ Y0 = 1 ∧ 1 ≤ g ∧ g ≤ 6) ∨
      (a0 = 1 ∧ F0 = 1 ∧ X0 = 0 ∧ Y0 = 0 ∧ 4 ≤ g ∧ g ≤ 6) ∨
      (a0 = 4 ∧ F0 = 2 ∧ X0 = 0 ∧ Y0 = 0 ∧ 0 ≤ g ∧ g ≤ 3) ∨
      (a0 = 5 ∧ F0 = 2 ∧ X0 = 0 ∧ Y0 = 0 ∧ 1 ≤ g ∧ g ≤ 4) ∨
      (a0 = 6 ∧ F0 = 2 ∧ X0 = 0 ∧ Y0 = 0 ∧ 2 ≤ g ∧ g ≤ 5))
    (ho1 : e1 ≤ 0 ∨
      (a1 = 0 ∧ F1 = 0 ∧ X1 = 0 ∧ Y1 = 1 ∧ 5 ≤ g ∧ g ≤ 6) ∨
      (a1 = 0 ∧ F1 = 0 ∧ X1 = 1 ∧ Y1 = 0 ∧ 5 ≤ g ∧ g ≤ 6) ∨
      (a1 = 0 ∧ F1 = 0 ∧ X1 = 1 ∧ Y1 = 1 ∧ 0 ≤ g ∧ g ≤ 6) ∨
      (a1 = 0 ∧ F1 = 1 ∧ X1 = 0 ∧ Y1 = 0 ∧ 3 ≤ g ∧ g ≤ 6) ∨
      (a1 = 1 ∧ F1 = 0 ∧ X1 = 0 ∧ Y1 = 1 ∧ 6 ≤ g ∧ g ≤ 6) ∨
      (a1 = 1 ∧ F1 = 0 ∧ X1 = 1 ∧ Y1 = 0 ∧ 6 ≤ g ∧ g ≤ 6) ∨
      (a1 = 1 ∧ F1 = 0 ∧ X1 = 1 ∧ Y1 = 1 ∧ 1 ≤ g ∧ g ≤ 6) ∨
      (a1 = 1 ∧ F1 = 1 ∧ X1 = 0 ∧ Y1 = 0 ∧ 4 ≤ g ∧ g ≤ 6) ∨
      (a1 = 4 ∧ F1 = 2 ∧ X1 = 0 ∧ Y1 = 0 ∧ 0 ≤ g ∧ g ≤ 3) ∨
      (a1 = 5 ∧ F1 = 2 ∧ X1 = 0 ∧ Y1 = 0 ∧ 1 ≤ g ∧ g ≤ 4) ∨
      (a1 = 6 ∧ F1 = 2 ∧ X1 = 0 ∧ Y1 = 0 ∧ 2 ≤ g ∧ g ≤ 5))
    (ho2 : e2 ≤ 0 ∨
      (a2 = 0 ∧ F2 = 0 ∧ X2 = 0 ∧ Y2 = 1 ∧ 5 ≤ g ∧ g ≤ 6) ∨
      (a2 = 0 ∧ F2 = 0 ∧ X2 = 1 ∧ Y2 = 0 ∧ 5 ≤ g ∧ g ≤ 6) ∨
      (a2 = 0 ∧ F2 = 0 ∧ X2 = 1 ∧ Y2 = 1 ∧ 0 ≤ g ∧ g ≤ 6) ∨
      (a2 = 0 ∧ F2 = 1 ∧ X2 = 0 ∧ Y2 = 0 ∧ 3 ≤ g ∧ g ≤ 6) ∨
      (a2 = 1 ∧ F2 = 0 ∧ X2 = 0 ∧ Y2 = 1 ∧ 6 ≤ g ∧ g ≤ 6) ∨
      (a2 = 1 ∧ F2 = 0 ∧ X2 = 1 ∧ Y2 = 0 ∧ 6 ≤ g ∧ g ≤ 6) ∨
      (a2 = 1 ∧ F2 = 0 ∧ X2 = 1 ∧ Y2 = 1 ∧ 1 ≤ g ∧ g ≤ 6) ∨
      (a2 = 1 ∧ F2 = 1 ∧ X2 = 0 ∧ Y2 = 0 ∧ 4 ≤ g ∧ g ≤ 6) ∨
      (a2 = 4 ∧ F2 = 2 ∧ X2 = 0 ∧ Y2 = 0 ∧ 0 ≤ g ∧ g ≤ 3) ∨
      (a2 = 5 ∧ F2 = 2 ∧ X2 = 0 ∧ Y2 = 0 ∧ 1 ≤ g ∧ g ≤ 4) ∨
      (a2 = 6 ∧ F2 = 2 ∧ X2 = 0 ∧ Y2 = 0 ∧ 2 ≤ g ∧ g ≤ 5))
    (ho3 : e3 ≤ 0 ∨
      (a3 = 0 ∧ F3 = 0 ∧ X3 = 0 ∧ Y3 = 1 ∧ 5 ≤ g ∧ g ≤ 6) ∨
      (a3 = 0 ∧ F3 = 0 ∧ X3 = 1 ∧ Y3 = 0 ∧ 5 ≤ g ∧ g ≤ 6) ∨
      (a3 = 0 ∧ F3 = 0 ∧ X3 = 1 ∧ Y3 = 1 ∧ 0 ≤ g ∧ g ≤ 6) ∨
      (a3 = 0 ∧ F3 = 1 ∧ X3 = 0 ∧ Y3 = 0 ∧ 3 ≤ g ∧ g ≤ 6) ∨
      (a3 = 1 ∧ F3 = 0 ∧ X3 = 0 ∧ Y3 = 1 ∧ 6 ≤ g ∧ g ≤ 6) ∨
      (a3 = 1 ∧ F3 = 0 ∧ X3 = 1 ∧ Y3 = 0 ∧ 6 ≤ g ∧ g ≤ 6) ∨
      (a3 = 1 ∧ F3 = 0 ∧ X3 = 1 ∧ Y3 = 1 ∧ 1 ≤ g ∧ g ≤ 6) ∨
      (a3 = 1 ∧ F3 = 1 ∧ X3 = 0 ∧ Y3 = 0 ∧ 4 ≤ g ∧ g ≤ 6) ∨
      (a3 = 4 ∧ F3 = 2 ∧ X3 = 0 ∧ Y3 = 0 ∧ 0 ≤ g ∧ g ≤ 3) ∨
      (a3 = 5 ∧ F3 = 2 ∧ X3 = 0 ∧ Y3 = 0 ∧ 1 ≤ g ∧ g ≤ 4) ∨
      (a3 = 6 ∧ F3 = 2 ∧ X3 = 0 ∧ Y3 = 0 ∧ 2 ≤ g ∧ g ≤ 5))
    (ho4 : e4 ≤ 0 ∨
      (a4 = 0 ∧ F4 = 0 ∧ X4 = 0 ∧ Y4 = 1 ∧ 5 ≤ g ∧ g ≤ 6) ∨
      (a4 = 0 ∧ F4 = 0 ∧ X4 = 1 ∧ Y4 = 0 ∧ 5 ≤ g ∧ g ≤ 6) ∨
      (a4 = 0 ∧ F4 = 0 ∧ X4 = 1 ∧ Y4 = 1 ∧ 0 ≤ g ∧ g ≤ 6) ∨
      (a4 = 0 ∧ F4 = 1 ∧ X4 = 0 ∧ Y4 = 0 ∧ 3 ≤ g ∧ g ≤ 6) ∨
      (a4 = 1 ∧ F4 = 0 ∧ X4 = 0 ∧ Y4 = 1 ∧ 6 ≤ g ∧ g ≤ 6) ∨
      (a4 = 1 ∧ F4 = 0 ∧ X4 = 1 ∧ Y4 = 0 ∧ 6 ≤ g ∧ g ≤ 6) ∨
      (a4 = 1 ∧ F4 = 0 ∧ X4 = 1 ∧ Y4 = 1 ∧ 1 ≤ g ∧ g ≤ 6) ∨
      (a4 = 1 ∧ F4 = 1 ∧ X4 = 0 ∧ Y4 = 0 ∧ 4 ≤ g ∧ g ≤ 6) ∨
      (a4 = 4 ∧ F4 = 2 ∧ X4 = 0 ∧ Y4 = 0 ∧ 0 ≤ g ∧ g ≤ 3) ∨
      (a4 = 5 ∧ F4 = 2 ∧ X4 = 0 ∧ Y4 = 0 ∧ 1 ≤ g ∧ g ≤ 4) ∨
      (a4 = 6 ∧ F4 = 2 ∧ X4 = 0 ∧ Y4 = 0 ∧ 2 ≤ g ∧ g ≤ 5))
    (ho5 : e5 ≤ 0 ∨
      (a5 = 0 ∧ F5 = 0 ∧ X5 = 0 ∧ Y5 = 1 ∧ 5 ≤ g ∧ g ≤ 6) ∨
      (a5 = 0 ∧ F5 = 0 ∧ X5 = 1 ∧ Y5 = 0 ∧ 5 ≤ g ∧ g ≤ 6) ∨
      (a5 = 0 ∧ F5 = 0 ∧ X5 = 1 ∧ Y5 = 1 ∧ 0 ≤ g ∧ g ≤ 6) ∨
      (a5 = 0 ∧ F5 = 1 ∧ X5 = 0 ∧ Y5 = 0 ∧ 3 ≤ g ∧ g ≤ 6) ∨
      (a5 = 1 ∧ F5 = 0 ∧ X5 = 0 ∧ Y5 = 1 ∧ 6 ≤ g ∧ g ≤ 6) ∨
      (a5 = 1 ∧ F5 = 0 ∧ X5 = 1 ∧ Y5 = 0 ∧ 6 ≤ g ∧ g ≤ 6) ∨
      (a5 = 1 ∧ F5 = 0 ∧ X5 = 1 ∧ Y5 = 1 ∧ 1 ≤ g ∧ g ≤ 6) ∨
      (a5 = 1 ∧ F5 = 1 ∧ X5 = 0 ∧ Y5 = 0 ∧ 4 ≤ g ∧ g ≤ 6) ∨
      (a5 = 4 ∧ F5 = 2 ∧ X5 = 0 ∧ Y5 = 0 ∧ 0 ≤ g ∧ g ≤ 3) ∨
      (a5 = 5 ∧ F5 = 2 ∧ X5 = 0 ∧ Y5 = 0 ∧ 1 ≤ g ∧ g ≤ 4) ∨
      (a5 = 6 ∧ F5 = 2 ∧ X5 = 0 ∧ Y5 = 0 ∧ 2 ≤ g ∧ g ≤ 5))
    (ho6 : e6 ≤ 0 ∨
      (a6 = 0 ∧ F6 = 0 ∧ X6 = 0 ∧ Y6 = 1 ∧ 5 ≤ g ∧ g ≤ 6) ∨
      (a6 = 0 ∧ F6 = 0 ∧ X6 = 1 ∧ Y6 = 0 ∧ 5 ≤ g ∧ g ≤ 6) ∨
      (a6 = 0 ∧ F6 = 0 ∧ X6 = 1 ∧ Y6 = 1 ∧ 0 ≤ g ∧ g ≤ 6) ∨
      (a6 = 0 ∧ F6 = 1 ∧ X6 = 0 ∧ Y6 = 0 ∧ 3 ≤ g ∧ g ≤ 6) ∨
      (a6 = 1 ∧ F6 = 0 ∧ X6 = 0 ∧ Y6 = 1 ∧ 6 ≤ g ∧ g ≤ 6) ∨
      (a6 = 1 ∧ F6 = 0 ∧ X6 = 1 ∧ Y6 = 0 ∧ 6 ≤ g ∧ g ≤ 6) ∨
      (a6 = 1 ∧ F6 = 0 ∧ X6 = 1 ∧ Y6 = 1 ∧ 1 ≤ g ∧ g ≤ 6) ∨
      (a6 = 1 ∧ F6 = 1 ∧ X6 = 0 ∧ Y6 = 0 ∧ 4 ≤ g ∧ g ≤ 6) ∨
      (a6 = 4 ∧ F6 = 2 ∧ X6 = 0 ∧ Y6 = 0 ∧ 0 ≤ g ∧ g ≤ 3) ∨
      (a6 = 5 ∧ F6 = 2 ∧ X6 = 0 ∧ Y6 = 0 ∧ 1 ≤ g ∧ g ≤ 4) ∨
      (a6 = 6 ∧ F6 = 2 ∧ X6 = 0 ∧ Y6 = 0 ∧ 2 ≤ g ∧ g ≤ 5))
    (hn : n0 ≤ n6 + 1) :
    (e0 + e1 + e2 + e3 + e4 + e5 + e6) ≤ 4 := by
  interval_cases a0
  all_goals (norm_num at hs1; subst hs1)
  all_goals (norm_num at hs2; subst hs2)
  all_goals (norm_num at hs3; subst hs3)
  all_goals (norm_num at hs4; subst hs4)
  all_goals (norm_num at hs5; subst hs5)
  all_goals (norm_num at hs6; subst hs6)
  all_goals (rcases ho0 with hz0 | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ <;> (try norm_num at ha) <;>
    first | (have := hz0; clear hp0) | (unfold BzPos at hp0))
  all_goals (rcases ho1 with hz1 | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ <;> (try norm_num at ha) <;>
    first | (have := hz1; clear hp1) | (unfold BzPos at hp1))
  all_goals (rcases ho2 with hz2 | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ <;> (try norm_num at ha) <;>
    first | (have := hz2; clear hp2) | (unfold BzPos at hp2))
  all_goals (rcases ho3 with hz3 | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ <;> (try norm_num at ha) <;>
    first | (have := hz3; clear hp3) | (unfold BzPos at hp3))
  all_goals (rcases ho4 with hz4 | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ <;> (try norm_num at ha) <;>
    first | (have := hz4; clear hp4) | (unfold BzPos at hp4))
  all_goals (rcases ho5 with hz5 | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ <;> (try norm_num at ha) <;>
    first | (have := hz5; clear hp5) | (unfold BzPos at hp5))
  all_goals (rcases ho6 with hz6 | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ | ⟨ha, rfl, rfl, rfl, hg1, hg2⟩ <;> (try norm_num at ha) <;>
    first | (have := hz6; clear hp6) | (unfold BzPos at hp6))
  all_goals first | omega | (unfold BzLink at *; omega)

theorem bz7_opt_22 (q r : ℕ) [hq : Fact q.Prime] [hr : Fact r.Prime] [h7 : Fact (Nat.Prime 7)]
    (h7q : 7 ≠ q) (hqr : q ≠ r) (h7r : 7 ≠ r) (hqi : bzi 7 q = 2) (hri : bzi 7 r = 2)
    (n i : ℕ) (hn : n < 7 * q * r) (hi : i < 7) :
    bzE 7 q r n i ≤ 1 ∧ (bzE 7 q r n i ≤ 0 ∨
      ((bzr 7 q r ((n : ℤ) - i) : ℤ) = 0 ∧ bzF 7 q r ((n : ℤ) - i) = 0 ∧ (if bzr r 7 q ((n : ℤ) - i) < bzi r 7 then 1 else 0 : ℤ) = 0 ∧ (if bzr q r 7 ((n : ℤ) - i) < bzi q 7 then 1 else 0 : ℤ) = 1 ∧ 5 ≤ ((n / (q * r) : ℕ) : ℤ) ∧ ((n / (q * r) : ℕ) : ℤ) ≤ 6) ∨
      ((bzr 7 q r ((n : ℤ) - i) : ℤ) = 0 ∧ bzF 7 q r ((n : ℤ) - i) = 0 ∧ (if bzr r 7 q ((n : ℤ) - i) < bzi r 7 then 1 else 0 : ℤ) = 1 ∧ (if bzr q r 7 ((n : ℤ) - i) < bzi q 7 then 1 else 0 : ℤ) = 0 ∧ 5 ≤ ((n / (q * r) : ℕ) : ℤ) ∧ ((n / (q * r) : ℕ) : ℤ) ≤ 6) ∨
      ((bzr 7 q r ((n : ℤ) - i) : ℤ) = 0 ∧ bzF 7 q r ((n : ℤ) - i) = 0 ∧ (if bzr r 7 q ((n : ℤ) - i) < bzi r 7 then 1 else 0 : ℤ) = 1 ∧ (if bzr q r 7 ((n : ℤ) - i) < bzi q 7 then 1 else 0 : ℤ) = 1 ∧ 0 ≤ ((n / (q * r) : ℕ) : ℤ) ∧ ((n / (q * r) : ℕ) : ℤ) ≤ 6) ∨
      ((bzr 7 q r ((n : ℤ) - i) : ℤ) = 0 ∧ bzF 7 q r ((n : ℤ) - i) = 1 ∧ (if bzr r 7 q ((n : ℤ) - i) < bzi r 7 then 1 else 0 : ℤ) = 0 ∧ (if bzr q r 7 ((n : ℤ) - i) < bzi q 7 then 1 else 0 : ℤ) = 0 ∧ 3 ≤ ((n / (q * r) : ℕ) : ℤ) ∧ ((n / (q * r) : ℕ) : ℤ) ≤ 6) ∨
      ((bzr 7 q r ((n : ℤ) - i) : ℤ) = 1 ∧ bzF 7 q r ((n : ℤ) - i) = 0 ∧ (if bzr r 7 q ((n : ℤ) - i) < bzi r 7 then 1 else 0 : ℤ) = 0 ∧ (if bzr q r 7 ((n : ℤ) - i) < bzi q 7 then 1 else 0 : ℤ) = 1 ∧ 6 ≤ ((n / (q * r) : ℕ) : ℤ) ∧ ((n / (q * r) : ℕ) : ℤ) ≤ 6) ∨
      ((bzr 7 q r ((n : ℤ) - i) : ℤ) = 1 ∧ bzF 7 q r ((n : ℤ) - i) = 0 ∧ (if bzr r 7 q ((n : ℤ) - i) < bzi r 7 then 1 else 0 : ℤ) = 1 ∧ (if bzr q r 7 ((n : ℤ) - i) < bzi q 7 then 1 else 0 : ℤ) = 0 ∧ 6 ≤ ((n / (q * r) : ℕ) : ℤ) ∧ ((n / (q * r) : ℕ) : ℤ) ≤ 6) ∨
      ((bzr 7 q r ((n : ℤ) - i) : ℤ) = 1 ∧ bzF 7 q r ((n : ℤ) - i) = 0 ∧ (if bzr r 7 q ((n : ℤ) - i) < bzi r 7 then 1 else 0 : ℤ) = 1 ∧ (if bzr q r 7 ((n : ℤ) - i) < bzi q 7 then 1 else 0 : ℤ) = 1 ∧ 1 ≤ ((n / (q * r) : ℕ) : ℤ) ∧ ((n / (q * r) : ℕ) : ℤ) ≤ 6) ∨
      ((bzr 7 q r ((n : ℤ) - i) : ℤ) = 1 ∧ bzF 7 q r ((n : ℤ) - i) = 1 ∧ (if bzr r 7 q ((n : ℤ) - i) < bzi r 7 then 1 else 0 : ℤ) = 0 ∧ (if bzr q r 7 ((n : ℤ) - i) < bzi q 7 then 1 else 0 : ℤ) = 0 ∧ 4 ≤ ((n / (q * r) : ℕ) : ℤ) ∧ ((n / (q * r) : ℕ) : ℤ) ≤ 6) ∨
      ((bzr 7 q r ((n : ℤ) - i) : ℤ) = 4 ∧ bzF 7 q r ((n : ℤ) - i) = 2 ∧ (if bzr r 7 q ((n : ℤ) - i) < bzi r 7 then 1 else 0 : ℤ) = 0 ∧ (if bzr q r 7 ((n : ℤ) - i) < bzi q 7 then 1 else 0 : ℤ) = 0 ∧ 0 ≤ ((n / (q * r) : ℕ) : ℤ) ∧ ((n / (q * r) : ℕ) : ℤ) ≤ 3) ∨
      ((bzr 7 q r ((n : ℤ) - i) : ℤ) = 5 ∧ bzF 7 q r ((n : ℤ) - i) = 2 ∧ (if bzr r 7 q ((n : ℤ) - i) < bzi r 7 then 1 else 0 : ℤ) = 0 ∧ (if bzr q r 7 ((n : ℤ) - i) < bzi q 7 then 1 else 0 : ℤ) = 0 ∧ 1 ≤ ((n / (q * r) : ℕ) : ℤ) ∧ ((n / (q * r) : ℕ) : ℤ) ≤ 4) ∨
      ((bzr 7 q r ((n : ℤ) - i) : ℤ) = 6 ∧ bzF 7 q r ((n : ℤ) - i) = 2 ∧ (if bzr r 7 q ((n : ℤ) - i) < bzi r 7 then 1 else 0 : ℤ) = 0 ∧ (if bzr q r 7 ((n : ℤ) - i) < bzi q 7 then 1 else 0 : ℤ) = 0 ∧ 2 ≤ ((n / (q * r) : ℕ) : ℤ) ∧ ((n / (q * r) : ℕ) : ℤ) ≤ 5)) := by
  have npq := prime_ndvd 7 q h7q
  have npr := prime_ndvd 7 r h7r
  set k : ℤ := (n : ℤ) - i with hk
  have hb : bzr q r 7 (k - q) = bzr q r 7 k := by
    have := bzr_shift_mul q r 7 k 1
    rwa [mul_one] at this
  have hF3 := bzF_sub_r 7 q r h7q hqr h7r (k - q)
  rw [hb] at hF3
  obtain ⟨s1, s2⟩ := bz_sums 7 q r
  have hP : (n : ℤ) < 7 * q * r := by exact_mod_cast hn
  have hip : (i : ℤ) + 1 ≤ 7 := by exact_mod_cast hi
  have hqr0 : 0 < q * r := Nat.mul_pos hq.out.pos hr.out.pos
  have hg : n / (q * r) < 7 := Nat.div_lt_of_lt_mul (by rw [show q * r * 7 = 7 * q * r by ring]; exact hn)
  have q0 : (0 : ℤ) ≤ q := by positivity
  have r0 : (0 : ℤ) ≤ r := by positivity
  have i0 : (0 : ℤ) ≤ i := by positivity
  exact bz7_loc_22 (bzi 7 q) (bzi 7 r) (n / (q * r)) (bzr 7 q r k) (bzr 7 q r (k - q))
    (bzr 7 q r (k - r)) (bzr 7 q r (k - q - r)) (bzF 7 q r k) (bzF 7 q r (k - q))
    (bzF 7 q r (k - r)) (bzF 7 q r (k - q - r))
    (if bzr r 7 q k < bzi r 7 then 1 else 0) (if bzr q r 7 k < bzi q 7 then 1 else 0)
    (bzE 7 q r n i) hqi hri (bzr_lt 7 q r k) hg
    (by split_ifs <;> simp) (by split_ifs <;> simp)
    (bzr_sub_q 7 q r npq npr k) (bzr_sub_r 7 q r npq npr k) (bzr_sub_r 7 q r npq npr (k - q))
    (by rw [bzF_sub_q 7 q r h7q hqr h7r k])
    (by rw [bzF_sub_r 7 q r h7q hqr h7r k])
    (by rw [hF3])
    (bzF_range 7 q r h7q hqr h7r _ (by omega) (by omega))
    (bzF_range 7 q r h7q hqr h7r _ (by omega) (by omega))
    (bzF_range 7 q r h7q hqr h7r _ (by omega) (by omega))
    (bzF_range 7 q r h7q hqr h7r _ (by omega) (by omega))
    (bz_z 7 q r h7q hqr h7r _ n (by omega)) (bz_z 7 q r h7q hqr h7r _ n (by omega))
    (bz_z 7 q r h7q hqr h7r _ n (by omega)) (bz_z 7 q r h7q hqr h7r _ n (by omega))
    (bz_w 7 q r h7q hqr h7r _ n (by omega)) (bz_w 7 q r h7q hqr h7r _ n (by omega))
    (bz_w 7 q r h7q hqr h7r _ n (by omega)) (bz_w 7 q r h7q hqr h7r _ n (by omega))
    (by unfold bzE
        rw [← hk]
        rw [bzs_F 7 q r h7q hqr h7r, bzs_F 7 q r h7q hqr h7r, bzs_F 7 q r h7q hqr h7r,
          bzs_F 7 q r h7q hqr h7r])

set_option maxHeartbeats 4000000 in
theorem bz7_22 (q r : ℕ) [hq : Fact q.Prime] [hr : Fact r.Prime] [h7 : Fact (Nat.Prime 7)]
    (h7q : 7 ≠ q) (hqr : q ≠ r) (h7r : 7 ≠ r) (hqi : bzi 7 q = 2) (hri : bzi 7 r = 2)
    (hq11 : 11 ≤ q) (hr11 : 11 ≤ r) (n : ℕ) (hn : n < 7 * q * r) :
    (cyclotomic (7 * q * r) ℤ).coeff n ≤ 4 := by
  have sq := bzi_spec 7 q (prime_ndvd 7 q h7q)
  have sr := bzi_spec 7 r (prime_ndvd 7 r h7r)
  rw [hqi] at sq
  rw [hri] at sr
  have h7z : (7 : ZMod 7) = 0 := by exact_mod_cast ZMod.natCast_self 7
  have hw : ((4 : ℕ) : ZMod 7) * ((q * r : ℕ) : ZMod 7) = 1 := by
    push_cast at sq sr ⊢
    linear_combination (2 * (r : ZMod 7)) * sq + sr - (0 * (q : ZMod 7) * r) * h7z
  rw [bloomE 7 q r h7q hqr h7r n hn]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  exact bz7_win_22
    (by exact_mod_cast hq11)
    (by positivity)
    (by exact_mod_cast bzr_lt q r 7 1)
    (by positivity)
    (by exact_mod_cast bzr_lt 7 q r _)
    (bz7_astep q r h7q h7r 4 (by norm_num) hw 4 (by norm_num) n 0 1 rfl)
    (bz7_astep q r h7q h7r 4 (by norm_num) hw 4 (by norm_num) n 1 2 rfl)
    (bz7_astep q r h7q h7r 4 (by norm_num) hw 4 (by norm_num) n 2 3 rfl)
    (bz7_astep q r h7q h7r 4 (by norm_num) hw 4 (by norm_num) n 3 4 rfl)
    (bz7_astep q r h7q h7r 4 (by norm_num) hw 4 (by norm_num) n 4 5 rfl)
    (bz7_astep q r h7q h7r 4 (by norm_num) hw 4 (by norm_num) n 5 6 rfl)
    (bz7_pos q r h7q hqr h7r 5 5 2 (by rw [hqi]; norm_num) (by rw [hri]; norm_num) (by rw [hri]; norm_num) ((n : ℤ) - (0 : ℕ)))
    (bz7_pos q r h7q hqr h7r 5 5 2 (by rw [hqi]; norm_num) (by rw [hri]; norm_num) (by rw [hri]; norm_num) ((n : ℤ) - (1 : ℕ)))
    (bz7_pos q r h7q hqr h7r 5 5 2 (by rw [hqi]; norm_num) (by rw [hri]; norm_num) (by rw [hri]; norm_num) ((n : ℤ) - (2 : ℕ)))
    (bz7_pos q r h7q hqr h7r 5 5 2 (by rw [hqi]; norm_num) (by rw [hri]; norm_num) (by rw [hri]; norm_num) ((n : ℤ) - (3 : ℕ)))
    (bz7_pos q r h7q hqr h7r 5 5 2 (by rw [hqi]; norm_num) (by rw [hri]; norm_num) (by rw [hri]; norm_num) ((n : ℤ) - (4 : ℕ)))
    (bz7_pos q r h7q hqr h7r 5 5 2 (by rw [hqi]; norm_num) (by rw [hri]; norm_num) (by rw [hri]; norm_num) ((n : ℤ) - (5 : ℕ)))
    (bz7_pos q r h7q hqr h7r 5 5 2 (by rw [hqi]; norm_num) (by rw [hri]; norm_num) (by rw [hri]; norm_num) ((n : ℤ) - (6 : ℕ)))
    (bz7_link q r h7q hqr n 0 1 rfl)
    (bz7_link q r h7q hqr n 1 2 rfl)
    (bz7_link q r h7q hqr n 2 3 rfl)
    (bz7_link q r h7q hqr n 3 4 rfl)
    (bz7_link q r h7q hqr n 4 5 rfl)
    (bz7_link q r h7q hqr n 5 6 rfl)
    (bz7_opt_22 q r h7q hqr h7r hqi hri n 0 hn (by norm_num)).1
    (bz7_opt_22 q r h7q hqr h7r hqi hri n 1 hn (by norm_num)).1
    (bz7_opt_22 q r h7q hqr h7r hqi hri n 2 hn (by norm_num)).1
    (bz7_opt_22 q r h7q hqr h7r hqi hri n 3 hn (by norm_num)).1
    (bz7_opt_22 q r h7q hqr h7r hqi hri n 4 hn (by norm_num)).1
    (bz7_opt_22 q r h7q hqr h7r hqi hri n 5 hn (by norm_num)).1
    (bz7_opt_22 q r h7q hqr h7r hqi hri n 6 hn (by norm_num)).1
    (bz7_opt_22 q r h7q hqr h7r hqi hri n 0 hn (by norm_num)).2
    (bz7_opt_22 q r h7q hqr h7r hqi hri n 1 hn (by norm_num)).2
    (bz7_opt_22 q r h7q hqr h7r hqi hri n 2 hn (by norm_num)).2
    (bz7_opt_22 q r h7q hqr h7r hqi hri n 3 hn (by norm_num)).2
    (bz7_opt_22 q r h7q hqr h7r hqi hri n 4 hn (by norm_num)).2
    (bz7_opt_22 q r h7q hqr h7r hqi hri n 5 hn (by norm_num)).2
    (bz7_opt_22 q r h7q hqr h7r hqi hri n 6 hn (by norm_num)).2
    (bz7_eta r hr11 n)

