import GUniversalDef
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace GQ
set_option synthInstance.maxSize 512
variable {q R V : ℕ} (hq : 4 ≤ q) (T : FullTile q) (row : Fin R → Fin q → Option (Fin V × Bool))

theorem Tile.neg_cell (U : Tile q) : ∃ x, U.B x = -1 := by
  by_contra! h
  have hn (x) : 0 ≤ U.B x := by
    have := U.bv x
    specialize h x
    rcases this with hz|hu
    · omega
    rw [abs_eq (by decide : (0 : ℤ) ≤ 1)] at hu
    omega
  have hp : 0 < ∑ t : Fin q, U.B (Function.update U.base 0 t) := by
    apply Finset.sum_pos' (fun _ _ => hn _)
    exact ⟨U.base 0,Finset.mem_univ _,by rw [Function.update_eq_self,U.bb]; decide⟩
  rw [U.bl 0 U.base] at hp
  exact lt_irrefl _ hp

theorem u_neg_probe (v : Fin V) :
    ∃ x, ∀ (S : Type) [CommRing S] (y : Fin V → S), uW hq T row y x = -y v := by
  obtain ⟨c,hc⟩ := T.toTile.neg_cell
  let z := join c (liftProbe hq (aRows q R) (aB q R v))
  refine ⟨z ∘ (uAxes q R V).symm,?_⟩
  intro S _ y
  have he : (z ∘ (uAxes q R V).symm) ∘ uAxes q R V = z := by
    funext i; simp [Function.comp_def]
  rw [uW,he]
  unfold z
  rw [liftW_probe]
  simp [FullTile.packG,FullTile.vbG,hc]

#print axioms u_neg_probe
end GQ
