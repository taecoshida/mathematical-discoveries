import Mathlib

/-!
# E3C Phase A: accepted binary families

This is a stand-alone, explicitly defined 7-state automaton.
It proves acceptance of three infinite families of least-significant-bit-first
words. It does NOT prove the converse or identify these words with the
quarter-plane excursion parity sequence.
-/

namespace E3CPhaseA

def next (s : Fin 7) (b : Bool) : Fin 7 :=
  match s.val, b with
  | 0, false => 1 | 0, true => 2
  | 1, false => 3 | 1, true => 4
  | 2, false => 4 | 2, true => 5
  | 3, false => 3 | 3, true => 6
  | 4, false => 6 | 4, true => 5
  | 5, false => 3 | 5, true => 5
  | _, _ => 6

def run : Fin 7 → List Bool → Fin 7
  | s, [] => s
  | s, b :: bs => run (next s b) bs

theorem ones_stay (k : Nat) :
    run 5 (List.replicate k true) = 5 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, run]
      simpa [next] using ih

theorem family_all_ones (k : Nat) :
    run 0 (true :: true :: true :: List.replicate k true) = 5 := by
  simp only [run]
  exact ones_stay k

theorem family_zero_ones (k : Nat) :
    run 0 (false :: true :: true :: List.replicate k true) = 5 := by
  simp only [run]
  exact ones_stay k

theorem family_one_zero_ones (k : Nat) :
    run 0 (true :: false :: true :: List.replicate k true) = 5 := by
  simp only [run]
  exact ones_stay k

end E3CPhaseA
