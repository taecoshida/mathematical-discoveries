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


/-- Any sequence obeying the recurrence equals the constructed solution. -/
theorem solution_unique (a : Nat → ZMod 2) (ha : recurrence a) :
    a = solution := by
  funext m
  have h : ∀ m : Nat, a m = solution m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases ha with ⟨ha0, ha1, ha2, har⟩
      rcases solution_satisfies with ⟨hs0, hs1, hs2, hsr⟩
      by_cases hm : m < 3
      · interval_cases m <;> simp_all
      · obtain ⟨n, rfl⟩ : ∃ n : Nat, m = n + 3 := by
          refine ⟨m - 3, ?_⟩
          omega
        rw [har n, hsr n, ih (n + 2) (by omega),
          ih (n + 1) (by omega)]
        split
        · rw [ih (n / 2) (by omega)]
        · rfl
  exact h m

/-- Existence and uniqueness in one Lean theorem, with no external assumptions. -/
theorem recurrence_existsUnique : ∃! a : Nat → ZMod 2, recurrence a := by
  refine ⟨solution, solution_satisfies, ?_⟩
  intro a ha
  exact (solution_unique a ha).symm


end E3CPhaseAExistence
