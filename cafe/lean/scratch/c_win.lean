-- Café project
open Polynomial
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

set_option maxHeartbeats 40000000 in
theorem bz7_win_22 {q s g a0 a1 a2 a3 a4 a5 a6 F0 F1 F2 F3 F4 F5 F6 X0 X1 X2 X3 X4 X5 X6 Y0 Y1 Y2 Y3 Y4 Y5 Y6 b0 b1 b2 b3 b4 b5 b6 n0 n1 n2 n3 n4 n5 n6 e0 e1 e2 e3 e4 e5 e6 : ℤ}
    (hq : 11 ≤ q) (hs0 : 0 ≤ s) (hsq : s < q) (ha0 : 0 ≤ a0) (ha0' : a0 < 7)
    (hs1 : a1 = if a0 < 4 then a0 + (7 - 4) else a0 - 4)
    (hs2 : a2 = if a1 < 4 then a1 + (7 - 4) else a1 - 4)
    (hs3 : a3 = if a2 < 4 then a2 + (7 - 4) else a2 - 4)
    (hs4 : a4 = if a3 < 4 then a3 + (7 - 4) else a3 - 4)
    (hs5 : a5 = if a4 < 4 then a4 + (7 - 4) else a4 - 4)
    (hs6 : a6 = if a5 < 4 then a5 + (7 - 4) else a5 - 4)
    (hp0 : BzPos 5 5 2 q a0 F0 X0 Y0 b0 n0)
    (hp1 : BzPos 5 5 2 q a1 F1 X1 Y1 b1 n1)
    (hp2 : BzPos 5 5 2 q a2 F2 X2 Y2 b2 n2)
    (hp3 : BzPos 5 5 2 q a3 F3 X3 Y3 b3 n3)
    (hp4 : BzPos 5 5 2 q a4 F4 X4 Y4 b4 n4)
    (hp5 : BzPos 5 5 2 q a5 F5 X5 Y5 b5 n5)
    (hp6 : BzPos 5 5 2 q a6 F6 X6 Y6 b6 n6)
    (hl1 : BzLink q s b0 b1 n0 n1)
    (hl2 : BzLink q s b1 b2 n1 n2)
    (hl3 : BzLink q s b2 b3 n2 n3)
    (hl4 : BzLink q s b3 b4 n3 n4)
    (hl5 : BzLink q s b4 b5 n4 n5)
    (hl6 : BzLink q s b5 b6 n5 n6)
    (ho0 : (a0 = 0 → e0 ≤ 1 ∧ (e0 ≤ 0 ∨ (F0 = 0 ∧ X0 = 0 ∧ Y0 = 1 ∧ 5 ≤ g ∧ g ≤ 6) ∨ (F0 = 0 ∧ X0 = 1 ∧ Y0 = 0 ∧ 5 ≤ g ∧ g ≤ 6) ∨ (F0 = 0 ∧ X0 = 1 ∧ Y0 = 1 ∧ 0 ≤ g ∧ g ≤ 6) ∨ (F0 = 1 ∧ X0 = 0 ∧ Y0 = 0 ∧ 3 ≤ g ∧ g ≤ 6))) ∧
      (a0 = 1 → e0 ≤ 1 ∧ (e0 ≤ 0 ∨ (F0 = 0 ∧ X0 = 0 ∧ Y0 = 1 ∧ 6 ≤ g ∧ g ≤ 6) ∨ (F0 = 0 ∧ X0 = 1 ∧ Y0 = 0 ∧ 6 ≤ g ∧ g ≤ 6) ∨ (F0 = 0 ∧ X0 = 1 ∧ Y0 = 1 ∧ 1 ≤ g ∧ g ≤ 6) ∨ (F0 = 1 ∧ X0 = 0 ∧ Y0 = 0 ∧ 4 ≤ g ∧ g ≤ 6))) ∧
      (a0 = 2 → e0 ≤ 1 ∧ (e0 ≤ 0 ∨ (F0 = 0 ∧ X0 = 0 ∧ Y0 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F0 = 0 ∧ X0 = 0 ∧ Y0 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F0 = 0 ∧ X0 = 0 ∧ Y0 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F0 = 0 ∧ X0 = 0 ∧ Y0 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a0 = 3 → e0 ≤ 1 ∧ (e0 ≤ 0 ∨ (F0 = 0 ∧ X0 = 0 ∧ Y0 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F0 = 0 ∧ X0 = 0 ∧ Y0 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F0 = 0 ∧ X0 = 0 ∧ Y0 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F0 = 0 ∧ X0 = 0 ∧ Y0 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a0 = 4 → e0 ≤ 1 ∧ (e0 ≤ 0 ∨ (F0 = 2 ∧ X0 = 0 ∧ Y0 = 0 ∧ 0 ≤ g ∧ g ≤ 3) ∨ (F0 = 0 ∧ X0 = 0 ∧ Y0 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F0 = 0 ∧ X0 = 0 ∧ Y0 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F0 = 0 ∧ X0 = 0 ∧ Y0 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a0 = 5 → e0 ≤ 1 ∧ (e0 ≤ 0 ∨ (F0 = 2 ∧ X0 = 0 ∧ Y0 = 0 ∧ 1 ≤ g ∧ g ≤ 4) ∨ (F0 = 0 ∧ X0 = 0 ∧ Y0 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F0 = 0 ∧ X0 = 0 ∧ Y0 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F0 = 0 ∧ X0 = 0 ∧ Y0 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a0 = 6 → e0 ≤ 1 ∧ (e0 ≤ 0 ∨ (F0 = 2 ∧ X0 = 0 ∧ Y0 = 0 ∧ 2 ≤ g ∧ g ≤ 5) ∨ (F0 = 0 ∧ X0 = 0 ∧ Y0 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F0 = 0 ∧ X0 = 0 ∧ Y0 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F0 = 0 ∧ X0 = 0 ∧ Y0 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))))
    (ho1 : (a1 = 0 → e1 ≤ 1 ∧ (e1 ≤ 0 ∨ (F1 = 0 ∧ X1 = 0 ∧ Y1 = 1 ∧ 5 ≤ g ∧ g ≤ 6) ∨ (F1 = 0 ∧ X1 = 1 ∧ Y1 = 0 ∧ 5 ≤ g ∧ g ≤ 6) ∨ (F1 = 0 ∧ X1 = 1 ∧ Y1 = 1 ∧ 0 ≤ g ∧ g ≤ 6) ∨ (F1 = 1 ∧ X1 = 0 ∧ Y1 = 0 ∧ 3 ≤ g ∧ g ≤ 6))) ∧
      (a1 = 1 → e1 ≤ 1 ∧ (e1 ≤ 0 ∨ (F1 = 0 ∧ X1 = 0 ∧ Y1 = 1 ∧ 6 ≤ g ∧ g ≤ 6) ∨ (F1 = 0 ∧ X1 = 1 ∧ Y1 = 0 ∧ 6 ≤ g ∧ g ≤ 6) ∨ (F1 = 0 ∧ X1 = 1 ∧ Y1 = 1 ∧ 1 ≤ g ∧ g ≤ 6) ∨ (F1 = 1 ∧ X1 = 0 ∧ Y1 = 0 ∧ 4 ≤ g ∧ g ≤ 6))) ∧
      (a1 = 2 → e1 ≤ 1 ∧ (e1 ≤ 0 ∨ (F1 = 0 ∧ X1 = 0 ∧ Y1 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F1 = 0 ∧ X1 = 0 ∧ Y1 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F1 = 0 ∧ X1 = 0 ∧ Y1 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F1 = 0 ∧ X1 = 0 ∧ Y1 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a1 = 3 → e1 ≤ 1 ∧ (e1 ≤ 0 ∨ (F1 = 0 ∧ X1 = 0 ∧ Y1 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F1 = 0 ∧ X1 = 0 ∧ Y1 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F1 = 0 ∧ X1 = 0 ∧ Y1 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F1 = 0 ∧ X1 = 0 ∧ Y1 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a1 = 4 → e1 ≤ 1 ∧ (e1 ≤ 0 ∨ (F1 = 2 ∧ X1 = 0 ∧ Y1 = 0 ∧ 0 ≤ g ∧ g ≤ 3) ∨ (F1 = 0 ∧ X1 = 0 ∧ Y1 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F1 = 0 ∧ X1 = 0 ∧ Y1 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F1 = 0 ∧ X1 = 0 ∧ Y1 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a1 = 5 → e1 ≤ 1 ∧ (e1 ≤ 0 ∨ (F1 = 2 ∧ X1 = 0 ∧ Y1 = 0 ∧ 1 ≤ g ∧ g ≤ 4) ∨ (F1 = 0 ∧ X1 = 0 ∧ Y1 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F1 = 0 ∧ X1 = 0 ∧ Y1 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F1 = 0 ∧ X1 = 0 ∧ Y1 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a1 = 6 → e1 ≤ 1 ∧ (e1 ≤ 0 ∨ (F1 = 2 ∧ X1 = 0 ∧ Y1 = 0 ∧ 2 ≤ g ∧ g ≤ 5) ∨ (F1 = 0 ∧ X1 = 0 ∧ Y1 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F1 = 0 ∧ X1 = 0 ∧ Y1 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F1 = 0 ∧ X1 = 0 ∧ Y1 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))))
    (ho2 : (a2 = 0 → e2 ≤ 1 ∧ (e2 ≤ 0 ∨ (F2 = 0 ∧ X2 = 0 ∧ Y2 = 1 ∧ 5 ≤ g ∧ g ≤ 6) ∨ (F2 = 0 ∧ X2 = 1 ∧ Y2 = 0 ∧ 5 ≤ g ∧ g ≤ 6) ∨ (F2 = 0 ∧ X2 = 1 ∧ Y2 = 1 ∧ 0 ≤ g ∧ g ≤ 6) ∨ (F2 = 1 ∧ X2 = 0 ∧ Y2 = 0 ∧ 3 ≤ g ∧ g ≤ 6))) ∧
      (a2 = 1 → e2 ≤ 1 ∧ (e2 ≤ 0 ∨ (F2 = 0 ∧ X2 = 0 ∧ Y2 = 1 ∧ 6 ≤ g ∧ g ≤ 6) ∨ (F2 = 0 ∧ X2 = 1 ∧ Y2 = 0 ∧ 6 ≤ g ∧ g ≤ 6) ∨ (F2 = 0 ∧ X2 = 1 ∧ Y2 = 1 ∧ 1 ≤ g ∧ g ≤ 6) ∨ (F2 = 1 ∧ X2 = 0 ∧ Y2 = 0 ∧ 4 ≤ g ∧ g ≤ 6))) ∧
      (a2 = 2 → e2 ≤ 1 ∧ (e2 ≤ 0 ∨ (F2 = 0 ∧ X2 = 0 ∧ Y2 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F2 = 0 ∧ X2 = 0 ∧ Y2 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F2 = 0 ∧ X2 = 0 ∧ Y2 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F2 = 0 ∧ X2 = 0 ∧ Y2 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a2 = 3 → e2 ≤ 1 ∧ (e2 ≤ 0 ∨ (F2 = 0 ∧ X2 = 0 ∧ Y2 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F2 = 0 ∧ X2 = 0 ∧ Y2 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F2 = 0 ∧ X2 = 0 ∧ Y2 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F2 = 0 ∧ X2 = 0 ∧ Y2 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a2 = 4 → e2 ≤ 1 ∧ (e2 ≤ 0 ∨ (F2 = 2 ∧ X2 = 0 ∧ Y2 = 0 ∧ 0 ≤ g ∧ g ≤ 3) ∨ (F2 = 0 ∧ X2 = 0 ∧ Y2 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F2 = 0 ∧ X2 = 0 ∧ Y2 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F2 = 0 ∧ X2 = 0 ∧ Y2 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a2 = 5 → e2 ≤ 1 ∧ (e2 ≤ 0 ∨ (F2 = 2 ∧ X2 = 0 ∧ Y2 = 0 ∧ 1 ≤ g ∧ g ≤ 4) ∨ (F2 = 0 ∧ X2 = 0 ∧ Y2 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F2 = 0 ∧ X2 = 0 ∧ Y2 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F2 = 0 ∧ X2 = 0 ∧ Y2 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a2 = 6 → e2 ≤ 1 ∧ (e2 ≤ 0 ∨ (F2 = 2 ∧ X2 = 0 ∧ Y2 = 0 ∧ 2 ≤ g ∧ g ≤ 5) ∨ (F2 = 0 ∧ X2 = 0 ∧ Y2 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F2 = 0 ∧ X2 = 0 ∧ Y2 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F2 = 0 ∧ X2 = 0 ∧ Y2 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))))
    (ho3 : (a3 = 0 → e3 ≤ 1 ∧ (e3 ≤ 0 ∨ (F3 = 0 ∧ X3 = 0 ∧ Y3 = 1 ∧ 5 ≤ g ∧ g ≤ 6) ∨ (F3 = 0 ∧ X3 = 1 ∧ Y3 = 0 ∧ 5 ≤ g ∧ g ≤ 6) ∨ (F3 = 0 ∧ X3 = 1 ∧ Y3 = 1 ∧ 0 ≤ g ∧ g ≤ 6) ∨ (F3 = 1 ∧ X3 = 0 ∧ Y3 = 0 ∧ 3 ≤ g ∧ g ≤ 6))) ∧
      (a3 = 1 → e3 ≤ 1 ∧ (e3 ≤ 0 ∨ (F3 = 0 ∧ X3 = 0 ∧ Y3 = 1 ∧ 6 ≤ g ∧ g ≤ 6) ∨ (F3 = 0 ∧ X3 = 1 ∧ Y3 = 0 ∧ 6 ≤ g ∧ g ≤ 6) ∨ (F3 = 0 ∧ X3 = 1 ∧ Y3 = 1 ∧ 1 ≤ g ∧ g ≤ 6) ∨ (F3 = 1 ∧ X3 = 0 ∧ Y3 = 0 ∧ 4 ≤ g ∧ g ≤ 6))) ∧
      (a3 = 2 → e3 ≤ 1 ∧ (e3 ≤ 0 ∨ (F3 = 0 ∧ X3 = 0 ∧ Y3 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F3 = 0 ∧ X3 = 0 ∧ Y3 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F3 = 0 ∧ X3 = 0 ∧ Y3 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F3 = 0 ∧ X3 = 0 ∧ Y3 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a3 = 3 → e3 ≤ 1 ∧ (e3 ≤ 0 ∨ (F3 = 0 ∧ X3 = 0 ∧ Y3 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F3 = 0 ∧ X3 = 0 ∧ Y3 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F3 = 0 ∧ X3 = 0 ∧ Y3 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F3 = 0 ∧ X3 = 0 ∧ Y3 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a3 = 4 → e3 ≤ 1 ∧ (e3 ≤ 0 ∨ (F3 = 2 ∧ X3 = 0 ∧ Y3 = 0 ∧ 0 ≤ g ∧ g ≤ 3) ∨ (F3 = 0 ∧ X3 = 0 ∧ Y3 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F3 = 0 ∧ X3 = 0 ∧ Y3 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F3 = 0 ∧ X3 = 0 ∧ Y3 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a3 = 5 → e3 ≤ 1 ∧ (e3 ≤ 0 ∨ (F3 = 2 ∧ X3 = 0 ∧ Y3 = 0 ∧ 1 ≤ g ∧ g ≤ 4) ∨ (F3 = 0 ∧ X3 = 0 ∧ Y3 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F3 = 0 ∧ X3 = 0 ∧ Y3 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F3 = 0 ∧ X3 = 0 ∧ Y3 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a3 = 6 → e3 ≤ 1 ∧ (e3 ≤ 0 ∨ (F3 = 2 ∧ X3 = 0 ∧ Y3 = 0 ∧ 2 ≤ g ∧ g ≤ 5) ∨ (F3 = 0 ∧ X3 = 0 ∧ Y3 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F3 = 0 ∧ X3 = 0 ∧ Y3 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F3 = 0 ∧ X3 = 0 ∧ Y3 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))))
    (ho4 : (a4 = 0 → e4 ≤ 1 ∧ (e4 ≤ 0 ∨ (F4 = 0 ∧ X4 = 0 ∧ Y4 = 1 ∧ 5 ≤ g ∧ g ≤ 6) ∨ (F4 = 0 ∧ X4 = 1 ∧ Y4 = 0 ∧ 5 ≤ g ∧ g ≤ 6) ∨ (F4 = 0 ∧ X4 = 1 ∧ Y4 = 1 ∧ 0 ≤ g ∧ g ≤ 6) ∨ (F4 = 1 ∧ X4 = 0 ∧ Y4 = 0 ∧ 3 ≤ g ∧ g ≤ 6))) ∧
      (a4 = 1 → e4 ≤ 1 ∧ (e4 ≤ 0 ∨ (F4 = 0 ∧ X4 = 0 ∧ Y4 = 1 ∧ 6 ≤ g ∧ g ≤ 6) ∨ (F4 = 0 ∧ X4 = 1 ∧ Y4 = 0 ∧ 6 ≤ g ∧ g ≤ 6) ∨ (F4 = 0 ∧ X4 = 1 ∧ Y4 = 1 ∧ 1 ≤ g ∧ g ≤ 6) ∨ (F4 = 1 ∧ X4 = 0 ∧ Y4 = 0 ∧ 4 ≤ g ∧ g ≤ 6))) ∧
      (a4 = 2 → e4 ≤ 1 ∧ (e4 ≤ 0 ∨ (F4 = 0 ∧ X4 = 0 ∧ Y4 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F4 = 0 ∧ X4 = 0 ∧ Y4 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F4 = 0 ∧ X4 = 0 ∧ Y4 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F4 = 0 ∧ X4 = 0 ∧ Y4 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a4 = 3 → e4 ≤ 1 ∧ (e4 ≤ 0 ∨ (F4 = 0 ∧ X4 = 0 ∧ Y4 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F4 = 0 ∧ X4 = 0 ∧ Y4 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F4 = 0 ∧ X4 = 0 ∧ Y4 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F4 = 0 ∧ X4 = 0 ∧ Y4 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a4 = 4 → e4 ≤ 1 ∧ (e4 ≤ 0 ∨ (F4 = 2 ∧ X4 = 0 ∧ Y4 = 0 ∧ 0 ≤ g ∧ g ≤ 3) ∨ (F4 = 0 ∧ X4 = 0 ∧ Y4 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F4 = 0 ∧ X4 = 0 ∧ Y4 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F4 = 0 ∧ X4 = 0 ∧ Y4 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a4 = 5 → e4 ≤ 1 ∧ (e4 ≤ 0 ∨ (F4 = 2 ∧ X4 = 0 ∧ Y4 = 0 ∧ 1 ≤ g ∧ g ≤ 4) ∨ (F4 = 0 ∧ X4 = 0 ∧ Y4 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F4 = 0 ∧ X4 = 0 ∧ Y4 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F4 = 0 ∧ X4 = 0 ∧ Y4 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a4 = 6 → e4 ≤ 1 ∧ (e4 ≤ 0 ∨ (F4 = 2 ∧ X4 = 0 ∧ Y4 = 0 ∧ 2 ≤ g ∧ g ≤ 5) ∨ (F4 = 0 ∧ X4 = 0 ∧ Y4 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F4 = 0 ∧ X4 = 0 ∧ Y4 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F4 = 0 ∧ X4 = 0 ∧ Y4 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))))
    (ho5 : (a5 = 0 → e5 ≤ 1 ∧ (e5 ≤ 0 ∨ (F5 = 0 ∧ X5 = 0 ∧ Y5 = 1 ∧ 5 ≤ g ∧ g ≤ 6) ∨ (F5 = 0 ∧ X5 = 1 ∧ Y5 = 0 ∧ 5 ≤ g ∧ g ≤ 6) ∨ (F5 = 0 ∧ X5 = 1 ∧ Y5 = 1 ∧ 0 ≤ g ∧ g ≤ 6) ∨ (F5 = 1 ∧ X5 = 0 ∧ Y5 = 0 ∧ 3 ≤ g ∧ g ≤ 6))) ∧
      (a5 = 1 → e5 ≤ 1 ∧ (e5 ≤ 0 ∨ (F5 = 0 ∧ X5 = 0 ∧ Y5 = 1 ∧ 6 ≤ g ∧ g ≤ 6) ∨ (F5 = 0 ∧ X5 = 1 ∧ Y5 = 0 ∧ 6 ≤ g ∧ g ≤ 6) ∨ (F5 = 0 ∧ X5 = 1 ∧ Y5 = 1 ∧ 1 ≤ g ∧ g ≤ 6) ∨ (F5 = 1 ∧ X5 = 0 ∧ Y5 = 0 ∧ 4 ≤ g ∧ g ≤ 6))) ∧
      (a5 = 2 → e5 ≤ 1 ∧ (e5 ≤ 0 ∨ (F5 = 0 ∧ X5 = 0 ∧ Y5 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F5 = 0 ∧ X5 = 0 ∧ Y5 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F5 = 0 ∧ X5 = 0 ∧ Y5 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F5 = 0 ∧ X5 = 0 ∧ Y5 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a5 = 3 → e5 ≤ 1 ∧ (e5 ≤ 0 ∨ (F5 = 0 ∧ X5 = 0 ∧ Y5 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F5 = 0 ∧ X5 = 0 ∧ Y5 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F5 = 0 ∧ X5 = 0 ∧ Y5 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F5 = 0 ∧ X5 = 0 ∧ Y5 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a5 = 4 → e5 ≤ 1 ∧ (e5 ≤ 0 ∨ (F5 = 2 ∧ X5 = 0 ∧ Y5 = 0 ∧ 0 ≤ g ∧ g ≤ 3) ∨ (F5 = 0 ∧ X5 = 0 ∧ Y5 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F5 = 0 ∧ X5 = 0 ∧ Y5 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F5 = 0 ∧ X5 = 0 ∧ Y5 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a5 = 5 → e5 ≤ 1 ∧ (e5 ≤ 0 ∨ (F5 = 2 ∧ X5 = 0 ∧ Y5 = 0 ∧ 1 ≤ g ∧ g ≤ 4) ∨ (F5 = 0 ∧ X5 = 0 ∧ Y5 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F5 = 0 ∧ X5 = 0 ∧ Y5 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F5 = 0 ∧ X5 = 0 ∧ Y5 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a5 = 6 → e5 ≤ 1 ∧ (e5 ≤ 0 ∨ (F5 = 2 ∧ X5 = 0 ∧ Y5 = 0 ∧ 2 ≤ g ∧ g ≤ 5) ∨ (F5 = 0 ∧ X5 = 0 ∧ Y5 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F5 = 0 ∧ X5 = 0 ∧ Y5 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F5 = 0 ∧ X5 = 0 ∧ Y5 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))))
    (ho6 : (a6 = 0 → e6 ≤ 1 ∧ (e6 ≤ 0 ∨ (F6 = 0 ∧ X6 = 0 ∧ Y6 = 1 ∧ 5 ≤ g ∧ g ≤ 6) ∨ (F6 = 0 ∧ X6 = 1 ∧ Y6 = 0 ∧ 5 ≤ g ∧ g ≤ 6) ∨ (F6 = 0 ∧ X6 = 1 ∧ Y6 = 1 ∧ 0 ≤ g ∧ g ≤ 6) ∨ (F6 = 1 ∧ X6 = 0 ∧ Y6 = 0 ∧ 3 ≤ g ∧ g ≤ 6))) ∧
      (a6 = 1 → e6 ≤ 1 ∧ (e6 ≤ 0 ∨ (F6 = 0 ∧ X6 = 0 ∧ Y6 = 1 ∧ 6 ≤ g ∧ g ≤ 6) ∨ (F6 = 0 ∧ X6 = 1 ∧ Y6 = 0 ∧ 6 ≤ g ∧ g ≤ 6) ∨ (F6 = 0 ∧ X6 = 1 ∧ Y6 = 1 ∧ 1 ≤ g ∧ g ≤ 6) ∨ (F6 = 1 ∧ X6 = 0 ∧ Y6 = 0 ∧ 4 ≤ g ∧ g ≤ 6))) ∧
      (a6 = 2 → e6 ≤ 1 ∧ (e6 ≤ 0 ∨ (F6 = 0 ∧ X6 = 0 ∧ Y6 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F6 = 0 ∧ X6 = 0 ∧ Y6 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F6 = 0 ∧ X6 = 0 ∧ Y6 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F6 = 0 ∧ X6 = 0 ∧ Y6 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a6 = 3 → e6 ≤ 1 ∧ (e6 ≤ 0 ∨ (F6 = 0 ∧ X6 = 0 ∧ Y6 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F6 = 0 ∧ X6 = 0 ∧ Y6 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F6 = 0 ∧ X6 = 0 ∧ Y6 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F6 = 0 ∧ X6 = 0 ∧ Y6 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a6 = 4 → e6 ≤ 1 ∧ (e6 ≤ 0 ∨ (F6 = 2 ∧ X6 = 0 ∧ Y6 = 0 ∧ 0 ≤ g ∧ g ≤ 3) ∨ (F6 = 0 ∧ X6 = 0 ∧ Y6 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F6 = 0 ∧ X6 = 0 ∧ Y6 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F6 = 0 ∧ X6 = 0 ∧ Y6 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a6 = 5 → e6 ≤ 1 ∧ (e6 ≤ 0 ∨ (F6 = 2 ∧ X6 = 0 ∧ Y6 = 0 ∧ 1 ≤ g ∧ g ≤ 4) ∨ (F6 = 0 ∧ X6 = 0 ∧ Y6 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F6 = 0 ∧ X6 = 0 ∧ Y6 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F6 = 0 ∧ X6 = 0 ∧ Y6 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      (a6 = 6 → e6 ≤ 1 ∧ (e6 ≤ 0 ∨ (F6 = 2 ∧ X6 = 0 ∧ Y6 = 0 ∧ 2 ≤ g ∧ g ≤ 5) ∨ (F6 = 0 ∧ X6 = 0 ∧ Y6 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F6 = 0 ∧ X6 = 0 ∧ Y6 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F6 = 0 ∧ X6 = 0 ∧ Y6 = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))))
    (hn : n0 ≤ n6 + 1) :
    (e0 + e1 + e2 + e3 + e4 + e5 + e6) ≤ 4 := by
  interval_cases a0
  all_goals (norm_num at hs1; subst hs1)
  all_goals (norm_num at hs2; subst hs2)
  all_goals (norm_num at hs3; subst hs3)
  all_goals (norm_num at hs4; subst hs4)
  all_goals (norm_num at hs5; subst hs5)
  all_goals (norm_num at hs6; subst hs6)
  all_goals first
    | (obtain ⟨hb0, h0⟩ := ho0.1 rfl)
    | (obtain ⟨hb0, h0⟩ := ho0.2.1 rfl)
    | (obtain ⟨hb0, h0⟩ := ho0.2.2.1 rfl)
    | (obtain ⟨hb0, h0⟩ := ho0.2.2.2.1 rfl)
    | (obtain ⟨hb0, h0⟩ := ho0.2.2.2.2.1 rfl)
    | (obtain ⟨hb0, h0⟩ := ho0.2.2.2.2.2.1 rfl)
    | (obtain ⟨hb0, h0⟩ := ho0.2.2.2.2.2.2 rfl)
  all_goals clear ho0
  all_goals first
    | (obtain ⟨hb1, h1⟩ := ho1.1 rfl)
    | (obtain ⟨hb1, h1⟩ := ho1.2.1 rfl)
    | (obtain ⟨hb1, h1⟩ := ho1.2.2.1 rfl)
    | (obtain ⟨hb1, h1⟩ := ho1.2.2.2.1 rfl)
    | (obtain ⟨hb1, h1⟩ := ho1.2.2.2.2.1 rfl)
    | (obtain ⟨hb1, h1⟩ := ho1.2.2.2.2.2.1 rfl)
    | (obtain ⟨hb1, h1⟩ := ho1.2.2.2.2.2.2 rfl)
  all_goals clear ho1
  all_goals first
    | (obtain ⟨hb2, h2⟩ := ho2.1 rfl)
    | (obtain ⟨hb2, h2⟩ := ho2.2.1 rfl)
    | (obtain ⟨hb2, h2⟩ := ho2.2.2.1 rfl)
    | (obtain ⟨hb2, h2⟩ := ho2.2.2.2.1 rfl)
    | (obtain ⟨hb2, h2⟩ := ho2.2.2.2.2.1 rfl)
    | (obtain ⟨hb2, h2⟩ := ho2.2.2.2.2.2.1 rfl)
    | (obtain ⟨hb2, h2⟩ := ho2.2.2.2.2.2.2 rfl)
  all_goals clear ho2
  all_goals first
    | (obtain ⟨hb3, h3⟩ := ho3.1 rfl)
    | (obtain ⟨hb3, h3⟩ := ho3.2.1 rfl)
    | (obtain ⟨hb3, h3⟩ := ho3.2.2.1 rfl)
    | (obtain ⟨hb3, h3⟩ := ho3.2.2.2.1 rfl)
    | (obtain ⟨hb3, h3⟩ := ho3.2.2.2.2.1 rfl)
    | (obtain ⟨hb3, h3⟩ := ho3.2.2.2.2.2.1 rfl)
    | (obtain ⟨hb3, h3⟩ := ho3.2.2.2.2.2.2 rfl)
  all_goals clear ho3
  all_goals first
    | (obtain ⟨hb4, h4⟩ := ho4.1 rfl)
    | (obtain ⟨hb4, h4⟩ := ho4.2.1 rfl)
    | (obtain ⟨hb4, h4⟩ := ho4.2.2.1 rfl)
    | (obtain ⟨hb4, h4⟩ := ho4.2.2.2.1 rfl)
    | (obtain ⟨hb4, h4⟩ := ho4.2.2.2.2.1 rfl)
    | (obtain ⟨hb4, h4⟩ := ho4.2.2.2.2.2.1 rfl)
    | (obtain ⟨hb4, h4⟩ := ho4.2.2.2.2.2.2 rfl)
  all_goals clear ho4
  all_goals first
    | (obtain ⟨hb5, h5⟩ := ho5.1 rfl)
    | (obtain ⟨hb5, h5⟩ := ho5.2.1 rfl)
    | (obtain ⟨hb5, h5⟩ := ho5.2.2.1 rfl)
    | (obtain ⟨hb5, h5⟩ := ho5.2.2.2.1 rfl)
    | (obtain ⟨hb5, h5⟩ := ho5.2.2.2.2.1 rfl)
    | (obtain ⟨hb5, h5⟩ := ho5.2.2.2.2.2.1 rfl)
    | (obtain ⟨hb5, h5⟩ := ho5.2.2.2.2.2.2 rfl)
  all_goals clear ho5
  all_goals first
    | (obtain ⟨hb6, h6⟩ := ho6.1 rfl)
    | (obtain ⟨hb6, h6⟩ := ho6.2.1 rfl)
    | (obtain ⟨hb6, h6⟩ := ho6.2.2.1 rfl)
    | (obtain ⟨hb6, h6⟩ := ho6.2.2.2.1 rfl)
    | (obtain ⟨hb6, h6⟩ := ho6.2.2.2.2.1 rfl)
    | (obtain ⟨hb6, h6⟩ := ho6.2.2.2.2.2.1 rfl)
    | (obtain ⟨hb6, h6⟩ := ho6.2.2.2.2.2.2 rfl)
  all_goals clear ho6
  all_goals (try (
    have hw0 : e0 ≤ 0 := by
      rcases h0 with hz | ⟨_, _, _, hg1, _⟩ | ⟨_, _, _, hg1, _⟩ | ⟨_, _, _, hg1, _⟩ | ⟨_, _, _, hg1, _⟩
      · exact hz
      all_goals exact absurd hg1 (by norm_num)
    clear h0 hp0))
  all_goals (try (
    have hw1 : e1 ≤ 0 := by
      rcases h1 with hz | ⟨_, _, _, hg1, _⟩ | ⟨_, _, _, hg1, _⟩ | ⟨_, _, _, hg1, _⟩ | ⟨_, _, _, hg1, _⟩
      · exact hz
      all_goals exact absurd hg1 (by norm_num)
    clear h1 hp1))
  all_goals (try (
    have hw2 : e2 ≤ 0 := by
      rcases h2 with hz | ⟨_, _, _, hg1, _⟩ | ⟨_, _, _, hg1, _⟩ | ⟨_, _, _, hg1, _⟩ | ⟨_, _, _, hg1, _⟩
      · exact hz
      all_goals exact absurd hg1 (by norm_num)
    clear h2 hp2))
  all_goals (try (
    have hw3 : e3 ≤ 0 := by
      rcases h3 with hz | ⟨_, _, _, hg1, _⟩ | ⟨_, _, _, hg1, _⟩ | ⟨_, _, _, hg1, _⟩ | ⟨_, _, _, hg1, _⟩
      · exact hz
      all_goals exact absurd hg1 (by norm_num)
    clear h3 hp3))
  all_goals (try (
    have hw4 : e4 ≤ 0 := by
      rcases h4 with hz | ⟨_, _, _, hg1, _⟩ | ⟨_, _, _, hg1, _⟩ | ⟨_, _, _, hg1, _⟩ | ⟨_, _, _, hg1, _⟩
      · exact hz
      all_goals exact absurd hg1 (by norm_num)
    clear h4 hp4))
  all_goals (try (
    have hw5 : e5 ≤ 0 := by
      rcases h5 with hz | ⟨_, _, _, hg1, _⟩ | ⟨_, _, _, hg1, _⟩ | ⟨_, _, _, hg1, _⟩ | ⟨_, _, _, hg1, _⟩
      · exact hz
      all_goals exact absurd hg1 (by norm_num)
    clear h5 hp5))
  all_goals (try (
    have hw6 : e6 ≤ 0 := by
      rcases h6 with hz | ⟨_, _, _, hg1, _⟩ | ⟨_, _, _, hg1, _⟩ | ⟨_, _, _, hg1, _⟩ | ⟨_, _, _, hg1, _⟩
      · exact hz
      all_goals exact absurd hg1 (by norm_num)
    clear h6 hp6))
  all_goals (try (rcases h0 with hz0 | ⟨rfl, rfl, rfl, hg1, hg2⟩ | ⟨rfl, rfl, rfl, hg1, hg2⟩ | ⟨rfl, rfl, rfl, hg1, hg2⟩ | ⟨rfl, rfl, rfl, hg1, hg2⟩ <;>
    first
    | (exact absurd hg1 (by norm_num))
    | (have := hz0; omega)
    | (unfold BzPos at hp0)))
  all_goals (try (rcases h1 with hz1 | ⟨rfl, rfl, rfl, hg1, hg2⟩ | ⟨rfl, rfl, rfl, hg1, hg2⟩ | ⟨rfl, rfl, rfl, hg1, hg2⟩ | ⟨rfl, rfl, rfl, hg1, hg2⟩ <;>
    first
    | (exact absurd hg1 (by norm_num))
    | (have := hz1; omega)
    | (unfold BzPos at hp1)))
  all_goals (try (rcases h2 with hz2 | ⟨rfl, rfl, rfl, hg1, hg2⟩ | ⟨rfl, rfl, rfl, hg1, hg2⟩ | ⟨rfl, rfl, rfl, hg1, hg2⟩ | ⟨rfl, rfl, rfl, hg1, hg2⟩ <;>
    first
    | (exact absurd hg1 (by norm_num))
    | (have := hz2; omega)
    | (unfold BzPos at hp2)))
  all_goals (try (rcases h3 with hz3 | ⟨rfl, rfl, rfl, hg1, hg2⟩ | ⟨rfl, rfl, rfl, hg1, hg2⟩ | ⟨rfl, rfl, rfl, hg1, hg2⟩ | ⟨rfl, rfl, rfl, hg1, hg2⟩ <;>
    first
    | (exact absurd hg1 (by norm_num))
    | (have := hz3; omega)
    | (unfold BzPos at hp3)))
  all_goals (try (rcases h4 with hz4 | ⟨rfl, rfl, rfl, hg1, hg2⟩ | ⟨rfl, rfl, rfl, hg1, hg2⟩ | ⟨rfl, rfl, rfl, hg1, hg2⟩ | ⟨rfl, rfl, rfl, hg1, hg2⟩ <;>
    first
    | (exact absurd hg1 (by norm_num))
    | (have := hz4; omega)
    | (unfold BzPos at hp4)))
  all_goals (try (rcases h5 with hz5 | ⟨rfl, rfl, rfl, hg1, hg2⟩ | ⟨rfl, rfl, rfl, hg1, hg2⟩ | ⟨rfl, rfl, rfl, hg1, hg2⟩ | ⟨rfl, rfl, rfl, hg1, hg2⟩ <;>
    first
    | (exact absurd hg1 (by norm_num))
    | (have := hz5; omega)
    | (unfold BzPos at hp5)))
  all_goals (try (rcases h6 with hz6 | ⟨rfl, rfl, rfl, hg1, hg2⟩ | ⟨rfl, rfl, rfl, hg1, hg2⟩ | ⟨rfl, rfl, rfl, hg1, hg2⟩ | ⟨rfl, rfl, rfl, hg1, hg2⟩ <;>
    first
    | (exact absurd hg1 (by norm_num))
    | (have := hz6; omega)
    | (unfold BzPos at hp6)))
  all_goals first | omega | (unfold BzLink at *; omega)

