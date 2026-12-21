import QCore

namespace Q4
def rowEval {V R : Type*} [AddGroup R] (row : Fin 4 → Option (V × Bool))
    (w : V → R) (j : Fin 4) : R :=
  match row j with
  | none => 0
  | some (v,b) => if b then w v else -w v

def RowLaws {A V R : Type*} [AddGroup R] (row : A → Fin 4 → Option (V × Bool))
    (w : V → R) : Prop :=
  ∀ i, rowEval (row i) w 0 + rowEval (row i) w 1 + rowEval (row i) w 2 +
    rowEval (row i) w 3 = 0
end Q4
