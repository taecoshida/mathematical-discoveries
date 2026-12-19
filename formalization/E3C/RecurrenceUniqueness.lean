import Mathlib

/-!
# E3C Phase A: uniqueness for the quadratic coefficient recurrence

For F₂-valued coefficients, the equation
t³ E² + (1+t+t²) E = 1+t+t²+t⁴+t⁷
gives initial coefficients a₀=1, a₁=0, a₂=0 and, at degree n+3,
a_(n+3) = a_(n+2) + a_(n+1)
  + (if n is even then a_(n/2) else 0) + b_(n+3).
This file proves uniqueness of any sequence satisfying these conditions.
The connection to PowerSeries and existence of the explicit parity sequence
remain separate proof obligations.
-/

namespace E3CPhaseA

def forcing (n : Nat) : ZMod 2 :=
  if n = 0 || n = 1 || n = 2 || n = 4 || n = 7 then 1 else 0

def recurrence (a : Nat → ZMod 2) : Prop :=
  a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 0 ∧
  ∀ n, a (n + 3) =
    a (n + 2) + a (n + 1) +
      (if n % 2 = 0 then a (n / 2) else 0) + forcing (n + 3)

theorem recurrence_unique (a b : Nat → ZMod 2)
    (ha : recurrence a) (hb : recurrence b) : a = b := by
  funext m
  have h : ∀ m : Nat, a m = b m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases ha with ⟨ha0, ha1, ha2, har⟩
      rcases hb with ⟨hb0, hb1, hb2, hbr⟩
      by_cases hm : m < 3
      · interval_cases m <;> simp_all
      · obtain ⟨n, rfl⟩ : ∃ n : Nat, m = n + 3 := by
          refine ⟨m - 3, ?_⟩
          omega
        rw [har n, hbr n, ih (n + 2) (by omega),
          ih (n + 1) (by omega)]
        split
        · rw [ih (n / 2) (by omega)]
        · rfl
  exact h m

end E3CPhaseA
