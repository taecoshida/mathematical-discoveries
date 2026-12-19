import Mathlib

/-!
# E3C: conditional involution identities

The kernel-group generators have the forms
  (x,y) ↦ (x,(x+1)/y)
  (x,y) ↦ ((y²+y+1)/x,y).
On the nonzero locus these are involutions. These are algebraic
identities, not yet a construction of field automorphisms.
-/

namespace E3C

theorem invert_fraction (a y : ℚ) (ha : a ≠ 0) (hy : y ≠ 0) :
    a / (a / y) = y := by
  field_simp

theorem first_involution_y (x y : ℚ) (hx : x + 1 ≠ 0) (hy : y ≠ 0) :
    (x + 1) / ((x + 1) / y) = y := by
  exact invert_fraction (x + 1) y hx hy

theorem second_involution_x (x y : ℚ)
    (hpoly : y ^ 2 + y + 1 ≠ 0) (hx : x ≠ 0) :
    (y ^ 2 + y + 1) / ((y ^ 2 + y + 1) / x) = x := by
  exact invert_fraction (y ^ 2 + y + 1) x hpoly hx

end E3C
