import GFullTile
import GAssemblyLaws
import IsoForwardSum

namespace GQ.FullTile
variable {q R V : ℕ} (T : FullTile q) (row : Fin R → Fin q → Option (Fin V × Bool))
  {S : Type} [CommRing S] (y : Fin V → S)

noncomputable def raG (r : Fin R) := T.Agen S (rowEval (row r) y)
noncomputable def vbG (v : Fin V) (x : Cell q) := y v * (T.B x : S)
noncomputable def wcG (e : Occ q R) (x : Cell q) :=
  (T.s e.2 : S) * rowEval (row e.1) y e.2 * (T.C e.2 x : S)
noncomputable def sbG (e : Occ q R) (x : Cell q) :=
  (T.s e.2 : S) * (T.u e.2 : S) * rowEval (row e.1) y e.2 * (T.B x : S)

noncomputable def packG : Fin (aVars q R V) → Cell q → S :=
  aPack (T.raG row y) (T.vbG y) (T.wcG row y) (fun e x => T.raG row y e.1 x - T.wcG row y e x)
    (fun e x => T.sbG row y e x - T.wcG row y e x)

theorem packG_int (w : Fin V → ℤ) : T.packG row w = T.toTile.pack row w := by
  funext i x
  induction i using aCases <;> simp [packG,raG,vbG,wcG,sbG,T.aint,Tile.pack,Tile.ra,Tile.vb,Tile.wc,Tile.sb]

theorem packG_probe (v : Fin V) : T.packG row y (aB q R v) T.base = y v := by
  simp [packG,vbG,T.bb]

end GQ.FullTile
