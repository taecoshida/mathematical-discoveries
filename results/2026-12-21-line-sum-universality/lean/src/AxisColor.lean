import AxisRank

namespace AxisRank
open Label
variable {n : ℕ}

def rowSet : Row n → Set (Label n)
  | .baseE => {vertex none, extra, pair 0 false, pair 0 true}
  | .baseP => {vertex none, p false, p true}
  | .star i b => {vertex (some i), p false, pair i b}
  | .starV b => {vertex (some 0), p true, pair 0 b}
  | .starExtra b => {vertex (some 0), p b, extra}
  | .link i => {vertex (some i.castSucc), pair i.succ false, pair i.succ true}
  | .spoke e => {vertex e.val.1, p false, arm e}

def squareSet (e : Edge n) : Set (Label n) :=
  {vertex e.val.1, vertex e.val.2, arm e, arm (reverse e)}

def Allowed (c : Label n → Fin 3) : Prop :=
  (∀ r : Row n, ∃ a : Fin 3, ∀ l ∈ rowSet r, c l ≠ a) ∧
  ∀ e : Edge n,
    (c (arm e) = c (vertex e.val.1) ∧ c (arm (reverse e)) = c (vertex e.val.2)) ∨
    (c (arm e) = c (vertex e.val.2) ∧ c (arm (reverse e)) = c (vertex e.val.1) ∧
     (c (p false) = c (vertex e.val.1) ∨ c (p false) = c (vertex e.val.2)))

def Prescribed (x y z : Label n) : Prop :=
  (∃ r, x ∈ rowSet r ∧ y ∈ rowSet r ∧ z ∈ rowSet r) ∨
   ∃ e, x ∈ squareSet e ∧ y ∈ squareSet e ∧ z ∈ squareSet e

def Rainbow (c : Label n → Fin 3) (x y z : Label n) : Prop :=
  c x ≠ c y ∧ c x ≠ c z ∧ c y ≠ c z

end AxisRank
