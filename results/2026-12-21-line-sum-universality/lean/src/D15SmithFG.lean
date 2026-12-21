import D14SmithCoker
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Noetherian.Basic

namespace GQ
open Pres
variable {q : ℕ}

/-- A finite generating family and a finite family of relations suffice, even
when the target abelian group lives in a larger universe. -/
theorem fg_transpose_presentation (G : Type*) [AddCommGroup G] [h : IsAddFG G] :
    ∃ (R V : ℕ) (a : Fin R → Fin V → ℤ), Nonempty (G ≃+ TransposeCoker a) := by
  let : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr h
  obtain ⟨V, f, hf⟩ := Module.Finite.exists_fin' ℤ G
  obtain ⟨R, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (LinearMap.ker f))
  refine ⟨R,V,a,?_⟩
  unfold TransposeCoker
  rw [transpose_range,ha]
  exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective f.toAddMonoidHom hf).symm⟩

theorem fg_incidence_coker (hq : 4 ≤ q) (G : Type*) [AddCommGroup G] [IsAddFG G] :
    ∃ (D : ℕ) (m : Grid q (Fin D) → ℤ),
      Nonempty (G ≃+ TransposeCoker (incidence m)) := by
  obtain ⟨_,_,a,⟨e⟩⟩ := fg_transpose_presentation G
  obtain ⟨D,m,_,⟨f⟩⟩ := matrix_transpose_coker hq a
  exact ⟨D,m,⟨e.trans f⟩⟩

theorem fg_iff_incidence_coker (hq : 4 ≤ q) (G : Type*) [AddCommGroup G] :
    IsAddFG G ↔ ∃ (D : ℕ) (m : Grid q (Fin D) → ℤ),
      Nonempty (G ≃+ TransposeCoker (incidence m)) := by
  constructor
  · intro h
    exact fg_incidence_coker hq G
  · rintro ⟨D,m,⟨e⟩⟩
    apply Module.Finite.iff_addGroup_fg.mp
    exact Module.Finite.of_surjective e.symm.toAddMonoidHom.toIntLinearMap e.symm.surjective

#print axioms fg_transpose_presentation
#print axioms fg_incidence_coker
#print axioms fg_iff_incidence_coker
end GQ
