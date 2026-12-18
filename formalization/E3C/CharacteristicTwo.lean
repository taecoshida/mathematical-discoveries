import Mathlib

/-!
# MATH-E3C-001: characteristic-two identities (initial Lean scaffold)

This file proves only elementary algebraic identities used in the
kernel-group calculation. It does NOT formalize the six-element group,
orbit sum, Cartier automaton, or excursion parity theorem.

No `sorry` and no additional axioms are used.
-/

namespace E3C

theorem square_add (x y : ZMod 2) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  ring

theorem square_one_add (x : ZMod 2) :
    (1 + x) ^ 2 = 1 + x ^ 2 := by
  ring

theorem two_mul_zero (x : ZMod 2) :
    x + x = 0 := by
  ring

end E3C
