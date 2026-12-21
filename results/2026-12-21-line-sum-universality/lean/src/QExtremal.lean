import QUpper
import QDimensions

namespace Q4

/-- Attained primitive height at exact individual ratio two. -/
def AtTwo (D H : ℕ) : Prop :=
  ∃ (m : ℤ) (f : Grid (Fin D) → ℤ), 0 < m ∧ (H : ℤ) = 2 * m ∧ Profile m H f

theorem AtTwo.upper {D H : ℕ} (h : AtTwo D H) : H ≤ 4^(4^D : ℕ) := by
  obtain ⟨m,f,_,_,hp⟩ := h
  obtain ⟨x,hx⟩ := hp.2.2.2.2.1
  have hu := hp.height_le x
  rw [hx] at hu
  exact_mod_cast hu

open scoped Classical in
noncomputable def maxAtTwo (D : ℕ) : ℕ :=
  Nat.findGreatest (AtTwo D) (4^(4^D : ℕ))

theorem AtTwo.le_max {D H : ℕ} (h : AtTwo D H) : H ≤ maxAtTwo D := by
  classical
  exact Nat.le_findGreatest h.upper h

theorem AtTwo.attained {D H : ℕ} (h : AtTwo D H) : AtTwo D (maxAtTwo D) := by
  classical
  exact Nat.findGreatest_spec h.upper h

theorem upper_as_two (D : ℕ) : (4 : ℕ)^(4^D : ℕ) = 2^(2^(2*D+1) : ℕ) := by
  rw [pow_succ 2 (2*D), pow_mul 2 2 D, Nat.mul_comm _ 2, pow_mul 2 2]
  rfl

theorem maxAtTwo_upper (D : ℕ) : maxAtTwo D ≤ 2^(2^(2*D+1) : ℕ) := by
  classical
  rw [← upper_as_two]
  exact Nat.findGreatest_le _

theorem extremal_at {D : ℕ}
    (h : ∃ f : Grid (Fin D) → ℤ,
      Profile (2^(2^((D-12)/2)-1 : ℕ)) (2^(2^((D-12)/2) : ℕ)) f) :
    AtTwo D (maxAtTwo D) ∧
    (2:ℕ)^(2^((D-12)/2) : ℕ) ≤ maxAtTwo D ∧ maxAtTwo D ≤ 4^(4^D : ℕ) ∧
    (D-12)/2 ≤ Nat.log 2 (Nat.log 2 (maxAtTwo D)) ∧
    Nat.log 2 (Nat.log 2 (maxAtTwo D)) ≤ 2*D+1 := by
  obtain ⟨f,hf⟩ := h
  let N : ℕ := 2^((D-12)/2)
  have hn : 0 < N := Nat.pow_pos (by decide)
  have hw : AtTwo D (2^N) := by
    refine ⟨(2:ℤ)^(N-1), f, pow_pos (by decide) _, ?_, ?_⟩
    · rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_succ', Nat.sub_add_cancel hn]
    · rw [Nat.cast_pow, Nat.cast_ofNat]
      exact hf
  refine ⟨hw.attained, hw.le_max, hw.attained.upper, ?_, ?_⟩
  · have hl := Nat.log_mono_right (b := 2) (Nat.log_mono_right (b := 2) hw.le_max)
    simpa only [N, Nat.log_pow (by decide : 1 < 2)] using hl
  · have hu := Nat.log_mono_right (b := 2) (Nat.log_mono_right (b := 2) (maxAtTwo_upper D))
    simpa only [Nat.log_pow (by decide : 1 < 2)] using hu

#print axioms AtTwo.upper
#print axioms AtTwo.attained
#print axioms AtTwo.le_max
#print axioms upper_as_two
#print axioms maxAtTwo_upper
#print axioms extremal_at
end Q4
