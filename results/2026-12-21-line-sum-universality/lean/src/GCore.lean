import QCore

namespace GQ

abbrev Grid (q : ℕ) (I : Type*) := I → Fin q

def Lines {q : ℕ} {I R : Type*} [DecidableEq I] [AddCommMonoid R]
    (f : Grid q I → R) : Prop :=
  ∀ (j : I) (x : Grid q I), ∑ t : Fin q, f (Function.update x j t) = 0

def Circuit {q : ℕ} {I : Type*} [DecidableEq I] (f : Grid q I → ℚ) : Prop :=
  Lines f ∧ f ≠ 0 ∧ ∀ g : Grid q I → ℚ, Lines g → Q4.Supported f g →
    ∃ k : ℚ, ∀ x, g x = k * f x

def Profile {q : ℕ} {I : Type*} [DecidableEq I] (m H : ℤ) (f : Grid q I → ℤ) : Prop :=
  Lines f ∧ Circuit (fun x => (f x : ℚ)) ∧ Q4.Primitive f ∧
  (∃ x, |f x| = m) ∧ (∃ x, |f x| = H) ∧
  ∀ x, f x = 0 ∨ (m ≤ |f x| ∧ |f x| ≤ H)

end GQ
