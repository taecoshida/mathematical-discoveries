import Mathlib

/-!
# MATH-E3C-001: characteristic-two identities (initial Lean scaffold)

These are elementary identities in the finite field `ZMod 2`.
The proofs use exhaustive decision procedures over this two-element type.
They do NOT formalize the six-element kernel group, orbit sum,
Cartier automaton, or excursion parity theorem.

No `sorry` and no additional axioms are used.
-/

namespace E3C

theorem square_add (x y : ZMod 2) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  fin_cases x <;> fin_cases y <;> decide

theorem square_one_add (x : ZMod 2) :
    (1 + x) ^ 2 = 1 + x ^ 2 := by
  fin_cases x <;> decide

theorem two_mul_zero (x : ZMod 2) :
    x + x = 0 := by
  fin_cases x <;> decide

end E3C
