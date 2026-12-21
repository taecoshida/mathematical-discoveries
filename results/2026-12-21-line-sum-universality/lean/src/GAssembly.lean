import GTile
import GAssembleRows
import GRecurrence
namespace GQ.Tile
variable {q R V : ℕ} (T : Tile q) (row : Fin R → Fin q → Option (Fin V × Bool)) (w : Fin V → ℤ)

def sign (e : Occ q R) : Bool :=
  match row e.1 e.2 with
  | none => false
  | some (_,b) => if T.s e.2 * T.u e.2 = 1 then b else !b

def ra (r : Fin R) := T.A (rowEval (row r) w)
def vb (v : Fin V) (x : Cell q) := w v * T.B x
def wc (e : Occ q R) (x : Cell q) :=
  T.s e.2 * rowEval (row e.1) w e.2 * T.C e.2 x
def sb (e : Occ q R) (x : Cell q) :=
  T.s e.2 * T.u e.2 * rowEval (row e.1) w e.2 * T.B x

noncomputable def pack : Fin (aVars q R V) → Cell q → ℤ :=
  aPack (T.ra row w) (T.vb w) (T.wc row w) (fun e x => T.ra row w e.1 x - T.wc row w e x)
    (fun e x => T.sb row w e x - T.wc row w e x)
end GQ.Tile
