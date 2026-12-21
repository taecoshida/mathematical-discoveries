import GPackDefs
import GLift
import GAssembledGrowth

namespace GQ
set_option synthInstance.maxSize 512
abbrev UAxes (q R V : ℕ) := LiftAxes (Fin 4) (aRows q R) (aVars q R V)
abbrev UDim (q R V : ℕ) := 15 + Nat.clog 2 (2*(R*q)) + Nat.clog 2 (R+V+3*(R*q))

noncomputable def uAxes (q R V : ℕ) : UAxes q R V ≃ Fin (UDim q R V) :=
  Fintype.equivFinOfCardEq (by
    unfold UAxes LiftAxes aRows aVars UDim
    rw [Fintype.card_sum,Fintype.card_fin,Q4.axes_card]
    omega)

variable {q R V : ℕ} (hq : 4 ≤ q) (T : FullTile q) (row : Fin R → Fin q → Option (Fin V × Bool))

noncomputable def uW {S : Type} [CommRing S] (y : Fin V → S) (x : Grid q (Fin (UDim q R V))) : S :=
  liftW hq (assembleRow row (T.toTile.sign row)) (T.packG row y) (x ∘ uAxes q R V)

noncomputable def uMask : Grid q (Fin (UDim q R V)) → ℤ :=
  uW hq T row (fun _ => 1)

noncomputable def uRead (v : Fin V) : Grid q (Fin (UDim q R V)) :=
  join T.base (liftProbe hq (aRows q R) (aB q R v)) ∘ (uAxes q R V).symm

theorem u_probe {S : Type} [CommRing S] (y : Fin V → S) (v : Fin V) :
    uW hq T row y (uRead (R:=R) hq T v) = y v := by
  unfold uW uRead
  have he : (join T.base (liftProbe hq (aRows q R) (aB q R v)) ∘ (uAxes q R V).symm) ∘ uAxes q R V =
    join T.base (liftProbe hq (aRows q R) (aB q R v)) := by
    funext i; simp [Function.comp_def]
  rw [he,liftW_probe,T.packG_probe]

end GQ
