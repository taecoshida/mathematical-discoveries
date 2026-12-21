import GMarkov
import GUniversalTransfer
import D14NegProbe

namespace GQ
set_option synthInstance.maxSize 1024
variable {q R V : ℕ} (hq : 4 ≤ q) (T : FullTile q) (row : Fin R → Fin q → Option (Fin V × Bool))

/-- Indispensability for the column restriction. The ambient grid may have
additional paths using cells outside the mask. -/
theorem u_markov (y : Fin V → ℤ) (hy : Q4.Graver (RowLaws row) y) :
    Q4.TwoPoint (fun g => Lines g ∧ Q4.Supported (uMask hq T row) g) (uW hq T row y) ∧
    Q4.Indispensable (fun g => Lines g ∧ Q4.Supported (uMask hq T row) g) (uW hq T row y) := by
  suffices h : Q4.TwoPoint (fun g => Lines g ∧ Q4.Supported (uMask hq T row) g)
      (uW hq T row y) from ⟨h,h.indispensable⟩
  refine Q4.signedCopy_twoPoint _ _ _ (u_signedCopy hq T row)
    (fun i => ⟨uRead (R:=R) hq T i, fun z => u_probe hq T row z i⟩) ?_
    ⟨fun _ _ => by simp, fun _ _ => rfl⟩
    (fun z hz => ⟨u_lines hq T row z hz,u_supported hq T row z⟩)
    (fun g hg => u_inverse_int hq T row g hg.1 hg.2) y hy
  intro i
  obtain ⟨x,hx⟩ := u_neg_probe hq T row i
  exact ⟨x,hx ℤ⟩

#print axioms u_markov
end GQ
