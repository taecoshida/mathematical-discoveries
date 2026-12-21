import D16Face
import D15Application

noncomputable section
namespace GQ
variable {q d : ℕ} (M : Grid (q+1) (Fin d) → ℤ)
variable (K : Type) [Field K]

/-- The anchor coordinates give a linear injection, regardless of the mask
or of the characteristic. -/
def maskAnchorLinear : MaskSubmodule M K →ₗ[K] (Grid q (Fin d) → K) where
  toFun g := anchorRead g.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem maskAnchorLinear_inj : Function.Injective (maskAnchorLinear M K) := by
  intro g w h
  apply Subtype.ext
  exact (anchorExtend_read d g.val g.property.1).symm.trans
    ((congrArg (anchorExtend d) h).trans (anchorExtend_read d w.val w.property.1))

theorem nullity_anchor_bound :
    Module.finrank K (MaskSubmodule M K) ≤ q^d := by
  have h := LinearMap.finrank_le_finrank_of_injective (maskAnchorLinear_inj M K)
  simpa [Module.finrank_pi,Grid] using h

#print axioms nullity_anchor_bound
end GQ
