import GUniversal
import Graver

namespace GQ
set_option synthInstance.maxSize 512
variable {q R V : ℕ} (hq : 4 ≤ q) (T : FullTile q) (row : Fin R → Fin q → Option (Fin V × Bool))

def RowCircuit (y : Fin V → ℚ) : Prop :=
  RowLaws row y ∧ y ≠ 0 ∧ ∀ z : Fin V → ℚ, RowLaws row z → Q4.Supported y z →
    ∃ c : ℚ, ∀ v, z v = c * y v

theorem u_primitive_iff (y : Fin V → ℤ) :
    Q4.Primitive (uW hq T row y) ↔ Q4.Primitive y := by
  constructor
  · intro h d hd
    apply h
    intro x
    rcases u_slot hq T row x with e|⟨v,e|e⟩
    · simp [e]
    · rw [e]; exact hd v
    · rw [e]; exact dvd_neg.mpr (hd v)
  · intro h d hd
    apply h
    intro v
    simpa only [u_probe] using hd (uRead (R:=R) hq T v)

theorem u_circuit_iff (y : Fin V → ℚ) (hy : RowLaws row y) :
    Circuit (uW hq T row y) ↔ RowCircuit row y := by
  constructor
  · intro h
    refine ⟨hy,?_,?_⟩
    · intro e
      apply h.2.1
      funext x
      rcases u_slot hq T row x with h|⟨v,h|h⟩ <;> simp [h,e]
    · intro z hz hs
      obtain ⟨c,hc⟩ := h.2.2 (uW hq T row z) (u_lines hq T row z hz)
        ((u_support_iff hq T row y z).2 hs)
      exact ⟨c,fun v => by simpa only [u_probe] using hc (uRead (R:=R) hq T v)⟩
  · intro h
    refine ⟨u_lines hq T row y hy,?_,?_⟩
    · intro e
      apply h.2.1
      funext v
      simpa [u_probe] using congrFun e (uRead (R:=R) hq T v)
    · intro g hg hs
      have hs' : Q4.Supported (uMask hq T row) g := fun x hx => hs x (u_supported hq T row y x hx)
      obtain ⟨z,hz,rfl⟩ := u_inverse_rat hq T row g hg hs'
      obtain ⟨c,hc⟩ := h.2.2 z hz ((u_support_iff hq T row y z).1 hs)
      refine ⟨c,fun x => ?_⟩
      rcases u_slot hq T row x with e|⟨v,e|e⟩ <;> simp [e,hc,mul_neg]

theorem u_signedCopy : Q4.SignedCopy (uW hq T row) := by
  intro x
  rcases u_slot hq T row x with e|⟨i,e|e⟩
  · exact .inl (e ℤ)
  · exact .inr ⟨i,.inl (e ℤ)⟩
  · exact .inr ⟨i,.inr (e ℤ)⟩

theorem u_conformal_iff (z y : Fin V → ℤ) :
    Q4.Conformal (uW hq T row z) (uW hq T row y) ↔ Q4.Conformal z y :=
  Q4.signedCopy_conformal_iff _ (uRead (R:=R) hq T) (u_signedCopy hq T row) (u_probe hq T row) z y

theorem u_graver_iff (y : Fin V → ℤ) :
    Q4.Graver Lines (uW hq T row y) ↔ Q4.Graver (RowLaws row) y :=
  Q4.signedCopy_graver_iff _ (uRead (R:=R) hq T) _ _ (uMask hq T row)
    (u_signedCopy hq T row) (u_probe hq T row) (u_lines hq T row) (u_supported hq T row)
    (u_inverse_int hq T row) y

#print axioms u_primitive_iff
#print axioms u_circuit_iff
#print axioms u_conformal_iff
#print axioms u_graver_iff
end GQ
