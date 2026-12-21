import D14SmithMatrix
import D14CoeffBits
import D14Final

namespace GQ
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

/-- Universal realization of an arbitrary integer matrix, with logarithmic
axis bound in the size of its signed addition circuit. The selected
column set and readout are independent of the coefficient group. -/
theorem matrix_universal_D14 {q R V : ℕ} (hq : 4 ≤ q) (a : Fin R → Fin V → ℤ) :
    ∃ (D : ℕ) (M : Grid q (Fin D) → ℤ) (read : Fin V → Pres.Cell M),
      D ≤ UDim q (1 + R * (1 + V * (2 * Coeff.bits a + 2)))
          (1 + V + R * (V * (2 * Coeff.bits a + 2))) ∧ Function.Injective read ∧
      (∀ (G : Type) [AddCommGroup G] (x : Fin V → G),
        ((∀ i, ∑ j, a i j • x j = 0) ↔
        ∃! g : Grid q (Fin D) → G, (Lines g ∧ Q4.Supported M g) ∧
          (fun j => g (read j).val) = x) ∧
        (∀ g : Grid q (Fin D) → G, Lines g → Q4.Supported M g →
          (fun j => g (read j).val) = x → ∀ i, ∑ j, a i j • x j = 0)) ∧
      ∃ E : Pres.Presented (Pres.matrixRel a) ≃+ Pres.Presented (Pres.maskRel M),
        ∀ j, E (Pres.gen _ j) = Pres.gen _ (read j) := by
  obtain ⟨r,v,row,read,hr,hv,_,hinj,h⟩ := Coeff.compile a (by omega : 3 ≤ q) _ (Coeff.bits_bound a)
  let T := concreteRingTile hq
  refine ⟨UDim q r v,uMask hq T.toFullTile row,uCell hq T row ∘ read,?_,?_,?_,?_⟩
  · unfold UDim
    have hq' := Nat.mul_le_mul_right q hr
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.clog_mono_right 2 (Nat.mul_le_mul_left _ hq')) _)
      (Nat.clog_mono_right 2 (Nat.add_le_add (Nat.add_le_add hr hv) (Nat.mul_le_mul_left _ hq')))
  · intro i j hij
    apply hinj
    let y : Fin v → ℤ := fun k => (k.val : ℤ)
    have he := congrArg (fun x => uW hq T.toFullTile row y x) (congrArg Subtype.val hij)
    change uW hq T.toFullTile row y (uRead (R:=r) hq T.toFullTile (read i)) =
      uW hq T.toFullTile row y (uRead (R:=r) hq T.toFullTile (read j)) at he
    rw [u_probe,u_probe] at he
    exact Fin.ext (Int.ofNat_injective he)
  · intro G _ x
    obtain ⟨he,hu⟩ := h G
    constructor
    · constructor
      · intro hx
        obtain ⟨z,hz,hrz⟩ := (he x).mp hx
        refine ⟨uAddW hq T.toFullTile row z,⟨uAdd_forward hq T.toFullTile row z hz, ?_⟩,?_⟩
        · funext j
          exact (uAdd_probe hq T.toFullTile row z (read j)).trans (congrFun hrz j)
        · rintro g ⟨⟨hl,hs⟩,hread⟩
          obtain ⟨hg,hgg⟩ := u_inverse_group hq T row g hl hs
          have hread' : (g ∘ uRead (R:=r) hq T.toFullTile) ∘ read = z ∘ read :=
            hread.trans hrz.symm
          exact hgg.trans (congrArg (uAddW hq T.toFullTile row) (hu _ _ hg hz hread'))
      · rintro ⟨g,⟨⟨hl,hs⟩,hread⟩,_⟩
        exact (he x).mpr ⟨g ∘ uRead (R:=r) hq T.toFullTile,
          (u_inverse_group hq T row g hl hs).1,hread⟩
    · intro g hl hs hread
      exact (he x).mpr ⟨g ∘ uRead (R:=r) hq T.toFullTile,
        (u_inverse_group hq T row g hl hs).1,hread⟩
  · obtain ⟨f,hf⟩ := Pres.equiv_of_read (Pres.matrixRel a) (Pres.rowRel row) read (by
      simpa only [Pres.sol_row, Pres.sol_matrix] using h)
    obtain ⟨g,hg⟩ := u_presentation hq T row
    exact ⟨f.trans g, fun j => (congrArg g (hf j)).trans (hg _)⟩

#print axioms matrix_universal_D14
end GQ
