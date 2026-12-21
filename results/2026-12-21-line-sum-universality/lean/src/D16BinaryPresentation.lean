import D15Binary
import D15Anchors
import D14SmithCoker

namespace GQ
open Pres
noncomputable section
set_option maxHeartbeats 600000
variable {d : ℕ} (M : Grid 2 (Fin d) → ℤ)

/-- In a proper binary mask, the universal generator table is zero.
Consequently the presentation itself is the trivial group. -/
theorem binary_grid_proper (hm : ∃ x, M x = 0) :
    Subsingleton (Presented (gridRel M)) := by
  let g := gen (gridRel M)
  have hg := (sol_grid M g).mp (taut (gridRel M))
  have hz : g = 0 := binary_mask_proper M hm g hg.1 hg.2
  have he : AddMonoidHom.id (Presented (gridRel M)) = 0 := by
    apply gen_ext
    intro x
    exact congrFun hz x
  exact ⟨fun a b => by
    have ha := DFunLike.congr_fun he a
    have hb := DFunLike.congr_fun he b
    exact ha.trans hb.symm⟩

theorem binary_grid_full (hm : ∀ x, M x ≠ 0) :
    Nonempty (Presented (gridRel M) ≃+ ℤ) := by
  let x₀ : Grid 2 (Fin d) := fun _ => 0
  let f : Grid 1 (Fin d) → ℤ := fun _ => 1
  let g : Grid 2 (Fin d) → ℤ := anchorExtend d f
  have hg : Sol (gridRel M) g := (sol_grid M g).mpr
    ⟨anchorExtend_lines d f, fun x h => (hm x h).elim⟩
  have hx : g x₀ = 1 := by
    exact congrFun (anchorRead_extend d f) (fun _ => 0)
  let a := descend (gridRel M) hg
  let b : ℤ →+ Presented (gridRel M) :=
    { toFun := fun n => n • gen (gridRel M) x₀
      map_zero' := zero_zsmul _
      map_add' := fun n m => add_zsmul _ _ _ }
  have hba : a.comp b = AddMonoidHom.id ℤ := by
    apply AddMonoidHom.ext
    intro n
    change a (n • gen (gridRel M) x₀) = n
    rw [map_zsmul, show a (gen (gridRel M) x₀) = g x₀ from descend_gen _ hg x₀, hx]
    simp
  have hgb : Lines (b ∘ g) := ((sol_grid M _).mp (post _ hg b)).1
  have hgen := (sol_grid M _).mp (taut (gridRel M))
  have he : b ∘ g = gen (gridRel M) := by
    have hh : (⟨b ∘ g,hgb⟩ : {f : Grid 2 (Fin d) → Presented (gridRel M) // Lines f}) =
        ⟨gen (gridRel M),hgen.1⟩ := by
      apply binary_read_injective x₀
      change b (g x₀) = gen (gridRel M) x₀
      simp [hx,b]
    exact congrArg Subtype.val hh
  have hab : b.comp a = AddMonoidHom.id _ := by
    apply gen_ext
    intro x
    change b (a (gen (gridRel M) x)) = gen (gridRel M) x
    rw [show a (gen (gridRel M) x) = g x from descend_gen _ hg x]
    exact congrFun he x
  exact ⟨{ toFun := a, invFun := b, left_inv := fun x => DFunLike.congr_fun hab x,
           right_inv := fun x => DFunLike.congr_fun hba x, map_add' := a.map_add }⟩

theorem binary_coker_classification :
    (∀ x, M x ≠ 0) ∧ Nonempty (TransposeCoker (incidence M) ≃+ ℤ) ∨
    (∃ x, M x = 0) ∧ Subsingleton (TransposeCoker (incidence M)) := by
  obtain ⟨e,_⟩ := remove_zero M
  have f : TransposeCoker (incidence M) ≃+ Presented (gridRel M) := by
    unfold TransposeCoker
    rw [transpose_range]
    exact (maskToSpan M).symm.trans e
  by_cases h : ∀ x, M x ≠ 0
  · obtain ⟨g⟩ := binary_grid_full M h
    exact .inl ⟨h,⟨f.trans g⟩⟩
  · push Not at h
    have := binary_grid_proper M h
    exact .inr ⟨h,⟨fun x y => f.injective (Subsingleton.elim _ _)⟩⟩

#print axioms binary_coker_classification
end
end GQ
