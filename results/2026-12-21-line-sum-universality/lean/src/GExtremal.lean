import GExtend
import GUpper
import QTheta

namespace GQ
open Asymptotics Filter
open Q4 (binaryLog binaryLog_pow binaryLog_double_mono)

/-- Restrict the attainable extrema by an arbitrary relation on minimum and height. -/
def Attains (q : ℕ) (A : ℤ → ℤ → Prop) (D H : ℕ) : Prop :=
  ∃ (m : ℤ) (f : Grid q (Fin D) → ℤ), 0 < m ∧ A m H ∧ Profile m H f

open scoped Classical in
noncomputable def maxHeight (q : ℕ) (A : ℤ → ℤ → Prop) (D : ℕ) : ℕ :=
  Nat.findGreatest (Attains q A D) (q^(q^D : ℕ))

variable {q D H : ℕ} {A : ℤ → ℤ → Prop}

theorem Attains.upper (h : Attains q A D H) (hq : 1 ≤ q) : H ≤ q^(q^D : ℕ) := by
  obtain ⟨m,f,_,_,hp⟩ := h
  obtain ⟨x,hx⟩ := hp.2.2.2.2.1
  have hu := hp.height_le hq x
  rw [hx] at hu
  exact_mod_cast hu

theorem Attains.le_max (h : Attains q A D H) (hq : 1 ≤ q) : H ≤ maxHeight q A D := by
  classical
  exact Nat.le_findGreatest (h.upper hq) h

theorem Attains.attained (h : Attains q A D H) (hq : 1 ≤ q) :
    Attains q A D (maxHeight q A D) := by
  classical
  exact Nat.findGreatest_spec (h.upper hq) h

theorem max_upper (q D : ℕ) (A : ℤ → ℤ → Prop) :
    maxHeight q A D ≤ q^(q^D : ℕ) := by
  classical
  exact Nat.findGreatest_le _

theorem max_upper_binary (q D : ℕ) (A : ℤ → ℤ → Prop) :
    maxHeight q A D ≤ 2^(2^(q*(D+1)) : ℕ) := by
  have h : q ≤ 2^q := Nat.lt_two_pow_self.le
  refine (max_upper q D A).trans ((Nat.pow_le_pow_left h _).trans ?_)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [pow_mul, pow_succ']
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left h D)

theorem theta_of_lower {N : ℕ}
    (low : ∀ D : ℕ, N ≤ D → 2^(2^((D-N)/2) : ℕ) ≤ maxHeight q A D) :
    (fun D : ℕ => binaryLog (binaryLog (maxHeight q A D))) =Θ[atTop] (fun D : ℕ => (D : ℝ)) := by
  have he : ∀ᶠ D : ℕ in atTop,
      ‖binaryLog (binaryLog (maxHeight q A D))‖ ≤ (q*2 : ℝ) * ‖(D : ℝ)‖ ∧
      ‖(D : ℝ)‖ ≤ 4 * ‖binaryLog (binaryLog (maxHeight q A D))‖ := by
    filter_upwards [eventually_ge_atTop (2*N+2)] with D hd
    have hl : (2:ℝ)^(2^((D-N)/2) : ℕ) ≤ (maxHeight q A D : ℝ) := by
      exact_mod_cast low D (by omega)
    have hu : (maxHeight q A D : ℝ) ≤ (2:ℝ)^(2^(q*(D+1)) : ℕ) := by
      exact_mod_cast max_upper_binary q D A
    have hp : (1:ℝ) < 2^(2^((D-N)/2) : ℕ) := one_lt_pow₀ (by norm_num) (by positivity)
    have hlo := binaryLog_double_mono hp hl
    have hhi := binaryLog_double_mono (hp.trans_le hl) hu
    simp only [binaryLog_pow,Nat.cast_pow,Nat.cast_ofNat] at hlo hhi
    rw [Real.norm_of_nonneg ((Nat.cast_nonneg _).trans hlo), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    constructor
    · apply hhi.trans
      exact_mod_cast (show q*(D+1) ≤ q*2*D by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left q (by omega))
    · apply le_trans _ (mul_le_mul_of_nonneg_left hlo (by norm_num : (0:ℝ) ≤ 4))
      exact_mod_cast (show D ≤ 4*((D-N)/2) by omega)
  exact ⟨isBigO_iff.mpr ⟨q*2,he.mono fun _ h => h.1⟩,
    isBigO_iff.mpr ⟨4,he.mono fun _ h => h.2⟩⟩

theorem at_two (hq : 4 ≤ q) (D : ℕ) (hd : 12 ≤ D) :
    Attains q (fun m H => H = 2*m) D (2^(2^((D-12)/2) : ℕ)) := by
  obtain ⟨f,hf⟩ := exact_growth hq D hd
  let N : ℕ := 2^((D-12)/2)
  have hn : 0 < N := Nat.pow_pos (by decide)
  refine ⟨(2:ℤ)^(N-1), f, pow_pos (by decide) _, ?_, ?_⟩
  · change (↑((2:ℕ)^N) : ℤ) = 2 * 2^(N-1)
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_succ', Nat.sub_add_cancel hn]
  · rw [Nat.cast_pow, Nat.cast_ofNat]
    exact hf

theorem double_log_theta (hq : 4 ≤ q) :
    (fun D : ℕ => binaryLog (binaryLog (maxHeight q (fun m H => H = 2*m) D))) =Θ[atTop]
      (fun D : ℕ => (D : ℝ)) :=
  theta_of_lower (N := 12) fun D hd => (at_two hq D hd).le_max (by omega)

#print axioms Attains.attained
#print axioms theta_of_lower
#print axioms double_log_theta
end GQ
