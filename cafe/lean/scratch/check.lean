example : (Polynomial.cyclotomic (3 * 5) ℤ).coeff 7 ∈ ({-1, 0, 1} : Set ℤ) :=
  migotti 3 5 (by decide) 7
