import Mathlib
import Mathlib.Tactic

/-!
# E3C: kernel-step invariance over characteristic-two fields

Unlike testing points in ZMod 2, these statements quantify over an
arbitrary field of characteristic two. In particular, they can be
instantiated in F₂(Y)(X), subject to nonvanishing hypotheses.
-/

namespace E3C

private def stepS {K : Type*} [Field K] (x y : K) : K :=
  1 / (x * y) + 1 / x + y / x + y + x / y

theorem first_kernel_invariance {K : Type*} [Field K] [CharP K 2]
    (x y : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x + 1 ≠ 0) :
    stepS x ((x + 1) / y) = stepS x y := by
  unfold stepS
  field_simp
  have htwo : (2 : K) = 0 := by
    exact CharP.cast_eq_zero_iff.mpr (by decide)
  have hthree : (3 : K) = 1 := by
    linear_combination htwo
  ring_nf
  simp only [hthree, htwo, zero_mul, mul_zero, add_zero]
  ring

end E3C
