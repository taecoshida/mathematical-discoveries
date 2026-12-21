import Final
import Mathlib.Data.Nat.Log

namespace LRDiscovery
open AxisRank

/-- Number of samples: an integer expression, no rounding ambiguity. -/
def sampleLength (K n : ℕ) : ℕ := 3^K * (6 * ((n+3).log2 + 1) + 2)

theorem sampleLog (K n : ℕ) :
    Real.log (↑((n+3)^2 * ((n+3)^2+1)^2 : ℕ) : ℝ) <
      ((3:ℝ)^K)⁻¹ * sampleLength K n := by
  let j := (n+3).log2 + 1
  let N := (n+3)^2 * ((n+3)^2+1)^2
  have h0 : 0 < N := by dsimp [N]; positivity
  have h1 : n+3 ≤ 2^j := (Nat.lt_log2_self).le
  have h2 : N ≤ 2*(n+3)^6 := by
    dsimp [N]
    rw [← demand_count n]
    exact demand_bound n
  have h3 : N ≤ 2^(6*j+1) := by
    calc
      N ≤ 2*(n+3)^6 := h2
      _ ≤ 2*(2^j)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 6)
      _ = 2^(6*j+1) := by rw [← pow_mul, pow_succ, Nat.mul_comm j 6, Nat.mul_comm 2]
  have h4 : Real.log (N : ℝ) ≤ Real.log ((2:ℝ)^(6*j+1)) := by
    apply Real.log_le_log (by exact_mod_cast h0)
    exact_mod_cast h3
  have h5 : Real.log (2:ℝ) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  rw [Real.log_pow] at h4
  have h6 : Real.log (N : ℝ) ≤ (6*j+1 : ℕ) := by
    exact h4.trans (by simpa using mul_le_mul_of_nonneg_left h5 (show 0 ≤ ((6*j+1:ℕ):ℝ) by positivity))
  change Real.log (N : ℝ) < ((3:ℝ)^K)⁻¹ * (sampleLength K n : ℝ)
  have he : ((3:ℝ)^K)⁻¹ * (sampleLength K n : ℝ) = (6*j+2:ℕ) := by
    unfold sampleLength
    push_cast
    dsimp [j]
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    push_cast
    rfl
  rw [he]
  have hs : (↑(6*j+1 : ℕ) : ℝ) < ↑(6*j+2 : ℕ) := by exact_mod_cast (show 6*j+1 < 6*j+2 by omega)
  exact h6.trans_lt hs

theorem sampleAxes (K n : ℕ) :
    4 * sampleLength K n = (24 * 3^K) * (n+3).log2 + 32*3^K := by
  unfold sampleLength
  ring

#print axioms sampleLog
#print axioms sampleAxes
end LRDiscovery
