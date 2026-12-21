import QExtremal
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Q4
open Asymptotics Filter

noncomputable def binaryLog (x : ℝ) := Real.log x / Real.log 2

theorem binaryLog_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    binaryLog x ≤ binaryLog y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy)
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).le

theorem binaryLog_pow (n : ℕ) : binaryLog ((2:ℝ)^n) = (n : ℝ) := by
  unfold binaryLog
  rw [Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

theorem binaryLog_double_mono {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    binaryLog (binaryLog x) ≤ binaryLog (binaryLog y) :=
  binaryLog_mono (div_pos (Real.log_pos hx) (Real.log_pos (by norm_num : (1:ℝ) < 2)))
    (binaryLog_mono (by linarith) hxy)

theorem real_log_bounds {D : ℕ}
    (low : 2^(2^((D-12)/2) : ℕ) ≤ maxAtTwo D) :
    (((D-12)/2 : ℕ) : ℝ) ≤ binaryLog (binaryLog (maxAtTwo D)) ∧
      binaryLog (binaryLog (maxAtTwo D)) ≤ ((2*D+1 : ℕ) : ℝ) := by
  have hl : (2:ℝ)^(2^((D-12)/2) : ℕ) ≤ (maxAtTwo D : ℝ) := by exact_mod_cast low
  have hu : (maxAtTwo D : ℝ) ≤ (2:ℝ)^(2^(2*D+1) : ℕ) := by exact_mod_cast maxAtTwo_upper D
  have hp : (1:ℝ) < 2^(2^((D-12)/2) : ℕ) :=
    one_lt_pow₀ (by norm_num) (by positivity)
  constructor
  · simpa only [binaryLog_pow,Nat.cast_pow,Nat.cast_ofNat] using binaryLog_double_mono hp hl
  · simpa only [binaryLog_pow,Nat.cast_pow,Nat.cast_ofNat] using
      binaryLog_double_mono (hp.trans_le hl) hu

theorem theta_of_lower
    (low : ∀ D : ℕ, 12 ≤ D → 2^(2^((D-12)/2) : ℕ) ≤ maxAtTwo D) :
    (fun D : ℕ => binaryLog (binaryLog (maxAtTwo D))) =Θ[atTop] (fun D : ℕ => (D : ℝ)) := by
  have he : ∀ᶠ D : ℕ in atTop,
      ‖binaryLog (binaryLog (maxAtTwo D))‖ ≤ 3 * ‖(D : ℝ)‖ ∧
      ‖(D : ℝ)‖ ≤ 4 * ‖binaryLog (binaryLog (maxAtTwo D))‖ := by
    filter_upwards [eventually_ge_atTop (26:ℕ)] with D hd
    obtain ⟨hl,hu⟩ := real_log_bounds (low D (by omega))
    rw [Real.norm_of_nonneg ((Nat.cast_nonneg _).trans hl), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    constructor
    · apply hu.trans
      exact_mod_cast (show 2*D+1 ≤ 3*D by omega)
    · apply le_trans _ (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 4))
      exact_mod_cast (show D ≤ 4*((D-12)/2) by omega)
  exact ⟨isBigO_iff.mpr ⟨3,he.mono fun _ h => h.1⟩,
    isBigO_iff.mpr ⟨4,he.mono fun _ h => h.2⟩⟩

#print axioms real_log_bounds
#print axioms theta_of_lower
end Q4
