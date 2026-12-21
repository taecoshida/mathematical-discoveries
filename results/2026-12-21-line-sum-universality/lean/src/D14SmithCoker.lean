import D14SmithSpan
import D14CoeffBits
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace GQ
namespace Pres
variable {I V : Type} [Fintype I] (a : I → V → ℤ)

abbrev TransposeCoker :=
  (V → ℤ) ⧸ (LinearMap.range (Matrix.of a).transpose.mulVecLin).toAddSubgroup

theorem transpose_range :
    LinearMap.range (Matrix.of a).transpose.mulVecLin = Submodule.span ℤ (Set.range a) := by
  rw [Matrix.range_mulVecLin]
  rfl

theorem transpose_quotient : TransposeCoker a = RowQuotient a := by
  unfold TransposeCoker RowQuotient
  rw [transpose_range]
end Pres

open Coeff

/-- The cokernels of the transpose maps, at the least uniform bit bound. -/
theorem matrix_transpose_coker {q R V : ℕ} (hq : 4 ≤ q) (a : Fin R → Fin V → ℤ) :
    ∃ (D : ℕ) (m : Grid q (Fin D) → ℤ),
      D ≤ UDim q (1 + R * (1 + V * (2 * bits a + 2))) (1 + V + R * (V * (2 * bits a + 2))) ∧
      Nonempty (Pres.TransposeCoker a ≃+ Pres.TransposeCoker (Pres.incidence m)) := by
  obtain ⟨D,m,_,hd,_,e,_⟩ := matrix_row_span hq a _ (bits_bound a)
  refine ⟨D,m,hd,?_⟩
  unfold Pres.TransposeCoker
  rw [Pres.transpose_range,Pres.transpose_range]
  exact ⟨e⟩

#print axioms matrix_transpose_coker
end GQ
