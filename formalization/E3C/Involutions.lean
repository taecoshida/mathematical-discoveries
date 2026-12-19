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

/-! Coordinate-pair maps. These are rational maps on pairs of field elements;
    the proofs require nonvanishing hypotheses and are not yet field automorphisms. -/

def firstStep {K : Type*} [Field K] (p : K × K) : K × K :=
  (p.1, (p.1 + 1) / p.2)

def secondStep {K : Type*} [Field K] (p : K × K) : K × K :=
  ((p.2 ^ 2 + p.2 + 1) / p.1, p.2)

theorem firstStep_twice {K : Type*} [Field K] (x y : K)
    (hx : x + 1 ≠ 0) (hy : y ≠ 0) :
    firstStep (firstStep (x, y)) = (x, y) := by
  apply Prod.ext
  · rfl
  · exact first_involution_y x y hx hy

theorem secondStep_twice {K : Type*} [Field K] (x y : K)
    (hp : y ^ 2 + y + 1 ≠ 0) (hx : x ≠ 0) :
    secondStep (secondStep (x, y)) = (x, y) := by
  apply Prod.ext
  · exact second_involution_x x y hp hx
  · rfl


/-! Pointwise invariance of the kernel step Laurent polynomial.
    This is a rational-function identity on the nonzero locus.
    Full field automorphisms and the order-three relation remain open. -/

def stepLaurent {K : Type*} [Field K] (p : K × K) : K :=
  (1 / (p.1 * p.2)) + (1 / p.1) + (p.2 / p.1) +
    p.2 + (p.1 / p.2)


/-! First kernel-generator invariance in characteristic two. -/

theorem stepLaurent_first_invariant
    (x y : ZMod 2) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x + 1 ≠ 0) :
    stepLaurent (firstStep (x, y)) = stepLaurent (x, y) := by
  fin_cases x <;> fin_cases y <;> decide


end E3C
