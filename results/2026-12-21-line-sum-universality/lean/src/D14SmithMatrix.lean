import D14SmithFinal
import D14Coeff

namespace GQ
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

/-- A bounded-dimensional column restriction presents the same abelian group as
the integer input, with each original generator sent to a distinct selected cell.
The bound uses the full bit width, even for zero coefficients. -/
theorem matrix_presentation {q R V : ℕ} (hq : 4 ≤ q) (a : Fin R → Fin V → ℤ) (b : ℕ)
    (hb : ∀ i j, (a i j).natAbs < 2^b) :
    ∃ (D : ℕ) (m : Grid q (Fin D) → ℤ) (read : Fin V → Pres.Cell m),
      D ≤ UDim q (1 + R * (1 + V * (2*b + 2))) (1 + V + R * (V * (2*b + 2))) ∧
      Function.Injective read ∧
      ∃ e : Pres.Presented (Pres.matrixRel a) ≃+ Pres.Presented (Pres.maskRel m),
        ∀ j, e (Pres.gen _ j) = Pres.gen _ (read j) := by
  obtain ⟨r,v,row,read,hr,hv,_,hinj,h⟩ := Coeff.compile a (by omega : 3 ≤ q) b hb
  let T := concreteRingTile hq
  refine ⟨UDim q r v, uMask hq T.toFullTile row, uCell hq T row ∘ read, ?_, ?_, ?_⟩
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
  · obtain ⟨f,hf⟩ := Pres.equiv_of_read (Pres.matrixRel a) (Pres.rowRel row) read (by
      simpa only [Pres.sol_row, Pres.sol_matrix] using h)
    obtain ⟨g,hg⟩ := u_presentation hq T row
    exact ⟨f.trans g, fun j => (congrArg g (hf j)).trans (hg _)⟩

#print axioms matrix_presentation
end GQ
