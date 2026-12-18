-- Café project
open Polynomial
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

