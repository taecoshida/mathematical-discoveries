import Mathlib

/-!
# E3C: conditional kernel-generator involution identities

These algebraic identities hold in every field, including characteristic two.
They are pointwise statements on the nonzero locus, not yet a
formal construction of automorphisms of F₂(x,y).
-/

namespace E3C

theorem invert_fraction {K : Type*} [Field K] (a y : K)
    (ha : a ≠ 0) (hy : y ≠ 0) :
    a / (a / y) = y := by
  field_simp

theorem first_involution_y {K : Type*} [Field K] (x y : K)
    (hx : x + 1 ≠ 0) (hy : y ≠ 0) :
    (x + 1) / ((x + 1) / y) = y := by
  exact invert_fraction (x + 1) y hx hy

theorem second_involution_x {K : Type*} [Field K] (x y : K)
    (hpoly : y ^ 2 + y + 1 ≠ 0) (hx : x ≠ 0) :
    (y ^ 2 + y + 1) / ((y ^ 2 + y + 1) / x) = x := by
  exact invert_fraction (y ^ 2 + y + 1) x hpoly hx

end E3C
