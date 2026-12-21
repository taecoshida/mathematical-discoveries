import D16Profiles
import D16Rank

namespace GQ
open Pres
theorem binary_no_ZMod2 :
    ¬ ∃ (D : ℕ) (M : Grid 2 (Fin D) → ℤ),
      Nonempty (ZMod 2 ≃+ TransposeCoker (incidence M)) := by
  rintro ⟨D,M,⟨f⟩⟩
  rcases binary_coker_classification M with ⟨_,⟨e⟩⟩|⟨_,hs⟩
  · exact Infinite.not_finite (Finite.of_injective (f.trans e).symm (f.trans e).symm.injective)
  · exact zero_ne_one (f.injective (hs.elim (f 0) (f 1)))

theorem binary_not_universal : ¬ MatrixUniversal 2 := by
  intro h
  have hf : IsAddFG (ZMod 2) := Module.Finite.iff_addGroup_fg.mp Module.Finite.of_finite
  exact binary_no_ZMod2 ((fg_iff_of_matrix h (ZMod 2)).mp hf)

#print axioms binary_not_universal
end GQ
