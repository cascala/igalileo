-- Café project
open Polynomial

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
    ((a0 : ℤ) = 0 → e ≤ 1 ∧ (e ≤ 0 ∨ (F0 = 0 ∧ X = 0 ∧ Y = 1 ∧ 5 ≤ (g : ℤ) ∧ (g : ℤ) ≤ 6) ∨ (F0 = 0 ∧ X = 1 ∧ Y = 0 ∧ 5 ≤ (g : ℤ) ∧ (g : ℤ) ≤ 6) ∨ (F0 = 0 ∧ X = 1 ∧ Y = 1 ∧ 0 ≤ (g : ℤ) ∧ (g : ℤ) ≤ 6) ∨ (F0 = 1 ∧ X = 0 ∧ Y = 0 ∧ 3 ≤ (g : ℤ) ∧ (g : ℤ) ≤ 6))) ∧
      ((a0 : ℤ) = 1 → e ≤ 1 ∧ (e ≤ 0 ∨ (F0 = 0 ∧ X = 0 ∧ Y = 1 ∧ 6 ≤ (g : ℤ) ∧ (g : ℤ) ≤ 6) ∨ (F0 = 0 ∧ X = 1 ∧ Y = 0 ∧ 6 ≤ (g : ℤ) ∧ (g : ℤ) ≤ 6) ∨ (F0 = 0 ∧ X = 1 ∧ Y = 1 ∧ 1 ≤ (g : ℤ) ∧ (g : ℤ) ≤ 6) ∨ (F0 = 1 ∧ X = 0 ∧ Y = 0 ∧ 4 ≤ (g : ℤ) ∧ (g : ℤ) ≤ 6))) ∧
      ((a0 : ℤ) = 2 → e ≤ 1 ∧ (e ≤ 0 ∨ (F0 = 0 ∧ X = 0 ∧ Y = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F0 = 0 ∧ X = 0 ∧ Y = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F0 = 0 ∧ X = 0 ∧ Y = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F0 = 0 ∧ X = 0 ∧ Y = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      ((a0 : ℤ) = 3 → e ≤ 1 ∧ (e ≤ 0 ∨ (F0 = 0 ∧ X = 0 ∧ Y = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F0 = 0 ∧ X = 0 ∧ Y = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F0 = 0 ∧ X = 0 ∧ Y = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F0 = 0 ∧ X = 0 ∧ Y = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      ((a0 : ℤ) = 4 → e ≤ 1 ∧ (e ≤ 0 ∨ (F0 = 2 ∧ X = 0 ∧ Y = 0 ∧ 0 ≤ (g : ℤ) ∧ (g : ℤ) ≤ 3) ∨ (F0 = 0 ∧ X = 0 ∧ Y = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F0 = 0 ∧ X = 0 ∧ Y = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F0 = 0 ∧ X = 0 ∧ Y = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      ((a0 : ℤ) = 5 → e ≤ 1 ∧ (e ≤ 0 ∨ (F0 = 2 ∧ X = 0 ∧ Y = 0 ∧ 1 ≤ (g : ℤ) ∧ (g : ℤ) ≤ 4) ∨ (F0 = 0 ∧ X = 0 ∧ Y = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F0 = 0 ∧ X = 0 ∧ Y = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F0 = 0 ∧ X = 0 ∧ Y = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) ∧
      ((a0 : ℤ) = 6 → e ≤ 1 ∧ (e ≤ 0 ∨ (F0 = 2 ∧ X = 0 ∧ Y = 0 ∧ 2 ≤ (g : ℤ) ∧ (g : ℤ) ≤ 5) ∨ (F0 = 0 ∧ X = 0 ∧ Y = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F0 = 0 ∧ X = 0 ∧ Y = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) ∨ (F0 = 0 ∧ X = 0 ∧ Y = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0))) := by
  subst hqi hri
  have hF0 : F0 = 0 ∨ F0 = 1 ∨ F0 = 2 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h
     norm_cast at h
     subst h
     norm_num at ha1
     subst ha1
     norm_num at ha2
     subst ha2
     norm_num at ha3
     subst ha3
     norm_num at hF1 hF2 hF3
     subst hF1 hF2 hF3
     rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> rcases hF0 with rfl | rfl | rfl <;>
       (norm_num at he
        subst he
        (try norm_num) <;> omega))

