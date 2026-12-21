import GPackDefs
import GRecoverPorts

namespace GQ.FullTile
variable {q R V : ℕ} (T : FullTile q) (row : Fin R → Fin q → Option (Fin V × Bool))

theorem packG_inverse
    (z : Fin (aVars q R V) → Cell q → ℚ) (hl : ∀ v, Lines (z v))
    (hr : ∀ x, Q4.RowLaws (assembleRow row (T.toTile.sign row)) (fun v => z v x))
    (hs : ∀ v, Q4.Supported (T.toTile.pack row (fun _ => 1) v) (z v)) :
    RowLaws row (fun v => z (aB q R v) T.base) ∧
    z = T.packG row (fun v => z (aB q R v) T.base) := by
  let y := fun v => z (aB q R v) T.base
  obtain ⟨hy,hpa,hb,hc⟩ := T.toTile.pack_recover_ports row (fun _ => 1) z hl hr hs
  have ha (r : Fin R) : z (aA q V r) = T.raG row y r := by
    apply T.agen_span (rowEval (row r) (fun _ => 1)) _ (hl _) _ _ (hpa r)
    simpa only [Tile.pack,aPack_A,Tile.ra] using hs (aA q V r)
  have law (x : Cell q) := (T.toTile.pack_law_iff row _).mp (hr x)
  refine ⟨hy, funext (aCases (q := q) (R := R) (V := V) ?_ ?_ ?_ ?_ ?_)⟩
  · simpa only [packG,aPack_A] using ha
  · intro v
    rw [packG,aPack_B]
    exact funext (hb v)
  · intro e
    rw [packG,aPack_C]
    exact funext (hc e)
  · intro e
    funext x
    rw [(law x e).1,ha,hc,packG,aPack_D]
    rfl
  · intro e
    funext x
    have he : (fun v => z (aB q R v) x) = (fun v => y v * T.B x) :=
      funext fun v => hb v x
    rw [(law x e).2,he,Tile.eval_right row y _ e,hc,packG,aPack_E,← mul_assoc]
    rfl

end GQ.FullTile
