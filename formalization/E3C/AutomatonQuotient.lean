import Mathlib

/-!
# E3C: exact finite-state quotient certificate

The eleven-state transition table and seven-state quotient are transcribed
from manuscript v4. This file proves that the quotient commutes with every
transition and preserves the output for arbitrarily long input words.
This is NOT yet a proof that the automaton computes excursion parity.
-/

namespace E3C

def output11 (s : Fin 11) : Bool :=
  match s.val with
  | 0 | 1 | 3 | 6 | 8 | 9 | 10 => true
  | _ => false

def next11 (s : Fin 11) (b : Bool) : Fin 11 :=
  match s.val, b with
  | 0, false => 1 | 0, true => 2
  | 1, false => 3 | 1, true => 4
  | 2, false => 5 | 2, true => 6
  | 3, false => 3 | 3, true => 7
  | 4, false => 7 | 4, true => 8
  | 5, false => 7 | 5, true => 9
  | 6, false => 3 | 6, true => 9
  | 7, _ => 7
  | 8, false => 3 | 8, true => 10
  | 9, false => 3 | 9, true => 6
  | 10, false => 3 | 10, true => 8
  | _, _ => 7

def quotient (s : Fin 11) : Fin 7 :=
  match s.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3
  | 4 | 5 => 4
  | 6 | 8 | 9 | 10 => 5
  | _ => 6

def output7 (s : Fin 7) : Bool :=
  match s.val with
  | 0 | 1 | 3 | 5 => true
  | _ => false

def next7 (s : Fin 7) (b : Bool) : Fin 7 :=
  match s.val, b with
  | 0, false => 1 | 0, true => 2
  | 1, false => 3 | 1, true => 4
  | 2, false => 4 | 2, true => 5
  | 3, false => 3 | 3, true => 6
  | 4, false => 6 | 4, true => 5
  | 5, false => 3 | 5, true => 5
  | _, _ => 6

theorem quotient_output (s : Fin 11) :
    output11 s = output7 (quotient s) := by
  fin_cases s <;> decide

theorem quotient_transition (s : Fin 11) (b : Bool) :
    quotient (next11 s b) = next7 (quotient s) b := by
  fin_cases s <;> cases b <;> decide

def run11 : Fin 11 → List Bool → Fin 11
  | s, [] => s
  | s, b :: bs => run11 (next11 s b) bs

def run7 : Fin 7 → List Bool → Fin 7
  | s, [] => s
  | s, b :: bs => run7 (next7 s b) bs

theorem quotient_run (s : Fin 11) (bs : List Bool) :
    quotient (run11 s bs) = run7 (quotient s) bs := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
      simp only [run11, run7]
      rw [ih, quotient_transition]

theorem quotient_accepts (bs : List Bool) :
    output11 (run11 0 bs) = output7 (run7 0 bs) := by
  rw [quotient_output, quotient_run]
  rfl

end E3C
