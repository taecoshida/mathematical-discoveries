import D14Smith
import GUniversal
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! Transfer from rings by embedding an arbitrary abelian group as the
square-zero summand of its idealization over the integers. -/
noncomputable section
namespace GQ
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
variable {q R V : ℕ} (hq : 4 ≤ q) (T : FullTile q)
  (row : Fin R → Fin q → Option (Fin V × Bool)) {G : Type} [AddCommGroup G]

local instance rightIntModule : Module ℤᵐᵒᵖ G :=
  Module.compHom G ((RingHom.id ℤ).fromOpposite (fun _ _ => mul_comm _ _))
local instance centralInt : IsCentralScalar ℤ G := ⟨fun _ _ => rfl⟩

private def embedG (G : Type) [AddCommGroup G] : G →+ TrivSqZeroExt ℤ G :=
  (TrivSqZeroExt.inrHom ℤ G).toAddMonoidHom
private def projG (G : Type) [AddCommGroup G] : TrivSqZeroExt ℤ G →+ G :=
  (TrivSqZeroExt.sndHom ℤ G).toAddMonoidHom

def uAddW (y : Fin V → G) :=
  projG G ∘ uW hq T row (embedG G ∘ y)

theorem uAdd_probe (y : Fin V → G) (v : Fin V) :
    uAddW hq T row y (uRead (R:=R) hq T v) = y v := by
  unfold uAddW
  rw [Function.comp_apply, u_probe]
  rfl

theorem uAdd_slot (x : Grid q (Fin (UDim q R V))) :
    (∀ (S : Type) [AddCommGroup S] (y : Fin V → S), uAddW hq T row y x = 0) ∨
    ∃ v, (∀ (S : Type) [AddCommGroup S] (y : Fin V → S), uAddW hq T row y x = y v) ∨
      (∀ (S : Type) [AddCommGroup S] (y : Fin V → S), uAddW hq T row y x = -y v) := by
  rcases u_slot hq T row x with h|⟨v,h|h⟩
  · left; intro S _ y; simp only [uAddW,Function.comp_apply,h,map_zero]
  · refine .inr ⟨v,.inl ?_⟩; intro S _ y
    unfold uAddW
    rw [Function.comp_apply,h]
    rfl
  · refine .inr ⟨v,.inr ?_⟩; intro S _ y
    unfold uAddW
    rw [Function.comp_apply,h,map_neg]
    rfl

theorem uAdd_forward (y : Fin V → G) (hy : RowLaws row y) :
    Lines (uAddW hq T row y) ∧ Q4.Supported (uMask hq T row) (uAddW hq T row y) := by
  have hy' := (Pres.sol_row _ _).mp (Pres.post _ ((Pres.sol_row row y).mpr hy) (embedG G))
  exact (Pres.sol_grid _ _).mp (Pres.post _ ((Pres.sol_grid _ _).mpr
    ⟨u_lines hq T row _ hy', u_supported hq T row _⟩) (projG G))

variable (inv : ∀ (S : Type) [CommRing S] (g : Grid q (Fin (UDim q R V)) → S),
  Lines g → Q4.Supported (uMask hq T row) g →
  RowLaws row (g ∘ uRead (R:=R) hq T) ∧ g = uW hq T row (g ∘ uRead (R:=R) hq T))
include inv

theorem uAdd_inverse (g : Grid q (Fin (UDim q R V)) → G)
    (hl : Lines g) (hs : Q4.Supported (uMask hq T row) g) :
    RowLaws row (g ∘ uRead (R:=R) hq T) ∧ g = uAddW hq T row (g ∘ uRead (R:=R) hq T) := by
  have h := (Pres.sol_grid _ _).mp (Pres.post _ ((Pres.sol_grid _ _).mpr ⟨hl,hs⟩) (embedG G))
  obtain ⟨hy,he⟩ := inv _ _ h.1 h.2
  exact ⟨(Pres.sol_row _ _).mp (Pres.post _ ((Pres.sol_row _ _).mpr hy) (projG G)),
    congrArg (fun f => projG G ∘ f) he⟩

theorem uAdd_presentation :
    ∃ e : Pres.Presented (Pres.rowRel row) ≃+ Pres.Presented (Pres.gridRel (uMask hq T row)),
      ∀ v, e (Pres.gen _ v) = Pres.gen _ (uRead (R:=R) hq T v) := by
  apply Pres.equiv_of_read
  intro S _
  simp only [Pres.sol_row, Pres.sol_grid]
  constructor
  · intro x
    constructor
    · intro hx
      exact ⟨_, uAdd_forward hq T row x hx, funext (uAdd_probe hq T row x)⟩
    · rintro ⟨g,⟨hl,hs⟩,rfl⟩
      exact (uAdd_inverse hq T row inv g hl hs).1
  · rintro g w ⟨hl,hs⟩ ⟨hl',hs'⟩ e
    exact (uAdd_inverse hq T row inv g hl hs).2.trans
      ((congrArg (uAddW hq T row) e).trans (uAdd_inverse hq T row inv w hl' hs').2.symm)

theorem uAdd_matrix_presentation {r v : ℕ} (a : Fin r → Fin v → ℤ) (read : Fin v → Fin V)
    (h : ∀ (S : Type) [AddCommGroup S],
        (∀ x : Fin v → S, (∀ i, ∑ j, a i j • x j = 0) ↔
          ∃ z, RowLaws row z ∧ z ∘ read = x) ∧
        ∀ z w : Fin V → S, RowLaws row z → RowLaws row w → z ∘ read = w ∘ read → z = w) :
    ∃ e : Pres.Presented (Pres.matrixRel a) ≃+ Pres.Presented (Pres.gridRel (uMask hq T row)),
      ∀ j, e (Pres.gen _ j) = Pres.gen _ (uRead (R:=R) hq T (read j)) := by
  obtain ⟨f,hf⟩ := Pres.equiv_of_read (Pres.matrixRel a) (Pres.rowRel row) read (by
    simpa only [Pres.sol_row, Pres.sol_matrix] using h)
  obtain ⟨g,hg⟩ := uAdd_presentation hq T row inv
  exact ⟨f.trans g, fun j => (congrArg g (hf j)).trans (hg _)⟩

#print axioms uAdd_slot
#print axioms uAdd_inverse
#print axioms uAdd_presentation
#print axioms uAdd_matrix_presentation
end GQ
