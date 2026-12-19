import Mathlib


/-!
# E3C Phase A: constructive existence for the coefficient recurrence

This constructs the unique sequence satisfying the recurrence arising from
the proposed quadratic equation. It does not yet identify its support with
the explicit powers-of-two parity families.
-/

namespace E3CPhaseAExistence

def forcing (n : Nat) : ZMod 2 :=
  if n = 0 || n = 1 || n = 2 || n = 4 || n = 7 then 1 else 0

def recurrence (a : Nat → ZMod 2) : Prop :=
  a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 0 ∧
  ∀ n, a (n + 3) = a (n + 2) + a (n + 1) +
    (if n % 2 = 0 then a (n / 2) else 0) + forcing (n + 3)

def solution (n : Nat) : ZMod 2 :=
  if h : n < 3 then
    if n = 0 then 1 else 0
  else
    solution (n - 1) + solution (n - 2) +
      (if (n - 3) % 2 = 0 then solution ((n - 3) / 2) else 0) + forcing n
termination_by n
decreasing_by all_goals omega

theorem solution_zero : solution 0 = 1 := by
  rw [solution]
  decide

theorem solution_one : solution 1 = 0 := by
  rw [solution]
  decide

theorem solution_two : solution 2 = 0 := by
  rw [solution]
  decide

theorem solution_step (n : Nat) :
    solution (n + 3) =
      solution (n + 2) + solution (n + 1) +
      (if n % 2 = 0 then solution (n / 2) else 0) + forcing (n + 3) := by
  conv_lhs => rw [solution]
  simp only [show ¬ n + 3 < 3 by omega, dite_false]
  simp only [show n + 3 - 1 = n + 2 by omega,
    show n + 3 - 2 = n + 1 by omega,
    show n + 3 - 3 = n by omega]

theorem solution_satisfies : recurrence solution := by
  exact ⟨solution_zero, solution_one, solution_two, solution_step⟩


end E3CPhaseAExistence
