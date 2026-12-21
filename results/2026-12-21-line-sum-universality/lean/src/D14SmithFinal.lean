import D14SmithGroup
import D14SmithMask
import D14Inverse

noncomputable section
namespace GQ
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
variable {q R V : ℕ} (hq : 4 ≤ q) (T : RingTile q)
  (row : Fin R → Fin q → Option (Fin V × Bool))

theorem u_inverse_group {G : Type} [AddCommGroup G] (g : Grid q (Fin (UDim q R V)) → G)
    (hl : Lines g) (hs : Q4.Supported (uMask hq T.toFullTile row) g) :
    RowLaws row (g ∘ uRead (R:=R) hq T.toFullTile) ∧
    g = uAddW hq T.toFullTile row (g ∘ uRead (R:=R) hq T.toFullTile) :=
  uAdd_inverse hq _ row (fun _ _ => u_inverse_read_ring hq T row) g hl hs

def uCell (v : Fin V) : Pres.Cell (uMask hq T.toFullTile row) :=
  ⟨uRead (R:=R) hq T.toFullTile v, by simp [uMask,u_probe]⟩

theorem u_presentation :
    ∃ e : Pres.Presented (Pres.rowRel row) ≃+
        Pres.Presented (Pres.maskRel (uMask hq T.toFullTile row)),
      ∀ v, e (Pres.gen _ v) = Pres.gen _ (uCell hq T row v) := by
  obtain ⟨f,hf⟩ := uAdd_presentation hq T.toFullTile row (fun _ _ => u_inverse_read_ring hq T row)
  obtain ⟨g,hg⟩ := Pres.remove_zero (uMask hq T.toFullTile row)
  exact ⟨f.trans g.symm, fun v => g.symm_apply_eq.mpr ((hf v).trans (hg (uCell hq T row v)).symm)⟩

#print axioms u_inverse_group
#print axioms u_presentation
end GQ
