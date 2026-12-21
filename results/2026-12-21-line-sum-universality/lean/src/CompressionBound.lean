import Compression
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace LRCompression
variable {D T : Type*} [Fintype D] [Fintype T] [DecidableEq T]

/-- A finite distribution, implemented by uniformly sampling T (repetitions
of the same coloring are allowed), suffices for simultaneous coverage. -/
theorem exp_cover (good : D → T → Prop) [DecidableRel good] (m : ℕ) (p : ℝ)
    (hT : 0 < Fintype.card T)
    (hbad : ∀ d, (Fintype.card {t : T // ¬ good d t} : ℝ) ≤
        (1-p) * (Fintype.card T : ℝ))
    (h : (Fintype.card D : ℝ) * Real.exp (-p * m) < 1) :
    ∃ w : Fin m → T, ∀ d : D, ∃ i, good d (w i) := by
  apply finite_cover
  have ht : 0 < (Fintype.card T : ℝ) := by exact_mod_cast hT
  have hp : 1 - p ≤ Real.exp (-p) := by
    linarith [Real.add_one_le_exp (-p)]
  have hd (d : D) : (Fintype.card {t : T // ¬good d t} : ℝ) ≤
      Real.exp (-p) * (Fintype.card T : ℝ) :=
    (hbad d).trans (mul_le_mul_of_nonneg_right hp ht.le)
  have hpow (d : D) : (Fintype.card {t : T // ¬good d t} : ℝ)^m ≤
      Real.exp (-p * m) * (Fintype.card T : ℝ)^m := by
    calc
      _ ≤ (Real.exp (-p) * (Fintype.card T : ℝ))^m :=
        pow_le_pow_left₀ (by positivity) (hd d) m
      _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
  have hsum : (∑ d : D, (Fintype.card {t : T // ¬ good d t} : ℝ)^m) <
      (Fintype.card T : ℝ)^m := by
    calc
      _ ≤ ∑ _ : D, Real.exp (-p * m) * (Fintype.card T : ℝ)^m :=
        Finset.sum_le_sum (fun d _ => hpow d)
      _ = (Fintype.card D : ℝ) * Real.exp (-p * m) * (Fintype.card T : ℝ)^m := by simp; ring
      _ < _ := by simpa using mul_lt_mul_of_pos_right h (pow_pos ht m)
  exact_mod_cast hsum

/-- Logarithmic sample length for a demand-uniform probability bound. -/
theorem log_cover (good : D → T → Prop) [DecidableRel good] (m : ℕ) (p : ℝ)
    (hT : 0 < Fintype.card T) (hD : 0 < Fintype.card D)
    (hbad : ∀ d, (Fintype.card {t : T // ¬ good d t} : ℝ) ≤
        (1-p) * (Fintype.card T : ℝ))
    (hm : Real.log (Fintype.card D : ℝ) < p * m) :
    ∃ w : Fin m → T, ∀ d : D, ∃ i, good d (w i) := by
  apply exp_cover good m p hT hbad
  have hd : 0 < (Fintype.card D : ℝ) := by exact_mod_cast hD
  calc
    _ = Real.exp (Real.log (Fintype.card D : ℝ) + (-p * m)) := by
      rw [Real.exp_add, Real.exp_log hd]
    _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

#print axioms exp_cover
#print axioms log_cover
end LRCompression
