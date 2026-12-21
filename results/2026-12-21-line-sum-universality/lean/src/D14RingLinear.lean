import D14Inverse
import GLinearKernel

namespace GQ
set_option synthInstance.maxSize 1024
variable {q R V : ℕ} (hq : 4 ≤ q) (T : RingTile q)
  (row : Fin R → Fin q → Option (Fin V × Bool)) (S : Type) [CommRing S]

/-- One fixed integral mask realizes the complete solution module over every
commutative ring. The inverse is literal restriction to the designated probes. -/
noncomputable def uRingLinearEquiv :
    RowSubmodule row S ≃ₗ[S] MaskSubmodule (uMask hq T.toFullTile row) S where
  __ := uLinearMap hq T.toFullTile row S
  invFun g := ⟨fun v => g.val (uRead (R:=R) hq T.toFullTile v),
    (u_inverse_read_ring hq T row g.val g.property.1 g.property.2).1⟩
  left_inv y := Subtype.ext (funext (u_probe hq T.toFullTile row y.val))
  right_inv g := Subtype.ext (u_inverse_read_ring hq T row g.val g.property.1 g.property.2).2.symm

@[simp] theorem uRingLinearEquiv_apply (y : RowSubmodule row S) :
    (uRingLinearEquiv hq T row S y).val = uW hq T.toFullTile row y.val := rfl

@[simp] theorem uRingLinearEquiv_read (g : MaskSubmodule (uMask hq T.toFullTile row) S) (v : Fin V) :
    ((uRingLinearEquiv hq T row S).symm g).val v = g.val (uRead (R:=R) hq T.toFullTile v) := rfl

/-- Signed copies commute with every additive change of coefficients. -/
theorem uW_map_additive {U : Type} [CommRing U] (f : S →+ U) (y : Fin V → S) :
    f ∘ uW hq T.toFullTile row y = uW hq T.toFullTile row (f ∘ y) := by
  funext x
  rcases u_slot hq T.toFullTile row x with e|⟨v,e|e⟩ <;>
    simp only [Function.comp_apply,e,map_zero,map_neg]

#print axioms uRingLinearEquiv
#print axioms uW_map_additive
end GQ
