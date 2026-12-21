import IsoForwardDefs
import IsoInverseMatch

namespace Q4
variable {R V : ℕ}

theorem iso_inverse (row : RowMap R V) (g : Grid (Option (CAxes R V)) → ℚ)
    (hg : Lines g) (hs : Supported (isoMask row) g) :
    ∃ y : Fin V → ℚ, RowLaws row y ∧ g = isoW row y := by
  let w : Fin V → ℤ := fun _ => 1
  let F := fComp row w
  let H := hComp row w
  have hf : ∀ k l, k ≠ l → LineSeparated (F k) (F l) := concrete_fsep
  have hh : ∀ k l, k ≠ l → LineSeparated (H k) (H l) := concrete_hsep
  have hm : isoMask row = layer (fun x => ∑ k, F k x) (fun x => ∑ e, H e x) := by
    simp only [isoMask, GlueData.W, cdata_Fcomp, cdata_Hcomp]
    rfl
  have hs' : Supported (fun p => (isoMask row p : ℚ)) g :=
    fun p hp => hs p (Int.cast_eq_zero.mp hp)
  rw [hm, rat_layer] at hs'
  obtain ⟨a,b,ha,hb,hsa,hsb,he,eg⟩ := layer_decompose hg hs'
  have asa : Supported (fun x => ∑ k, F k x) a :=
    fun x hx => hsa x (Int.cast_eq_zero.mpr hx)
  have bsb : Supported (fun x => ∑ k, H k x) b :=
    fun x hx => hsb x (Int.cast_eq_zero.mpr hx)
  obtain ⟨y,hy,ey,ey'⟩ := iso_matched (row := row) (w := w) (fun _ => one_ne_zero)
    (splitPart F a) (splitPart H b)
    (split_lines F a hf ha asa) (split_lines H b hh hb bsb)
    (split_supported F a) (split_supported H b)
    (split_match hf hh (fun x hx hx' => he x (congrArg (Int.cast : ℤ → ℚ)
      (separated_sum_overlap hf hh concrete_overlap x hx hx'))))
  refine ⟨y,hy,?_⟩
  rw [eg,isoW,← ey,← ey']
  exact congrArg₂ layer (funext (split_sum F a hf asa)).symm (funext (split_sum H b hh bsb)).symm

#print axioms iso_inverse
end Q4
