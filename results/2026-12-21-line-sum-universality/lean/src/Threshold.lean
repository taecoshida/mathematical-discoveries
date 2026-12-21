import Flat

/-!
A strict imbalance bound for arbitrary primitive ternary circuits.
The comparison of every entry against every nonzero entry avoids division
and does not require choosing a maximum.
-/
namespace TernaryAssembly
namespace Threshold

/-- Signed floor of the magnitude divided by m, on the range |a| < 3m. -/
def step (m a : ℤ) : ℤ :=
  if a = 0 then 0 else if 2*m ≤ a then 2 else if a ≤ -(2*m) then -2
  else if 0 < a then 1 else -1

theorem step_min {m a : ℤ} (hm : 0 < m) (ha : |a| = m) :
    m * step m a = a := by
  rcases (abs_eq hm.le).mp ha with rfl | h
  · rw [step, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left hm, mul_one]
  · rw [h, step, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), mul_neg_one]

private theorem ranges {m a : ℤ} (hm : 0 < m)
    (ha : a = 0 ∨ m ≤ |a| ∧ |a| < 3*m) :
    (a = 0 ∧ step m a = 0) ∨
    (m ≤ a ∧ a < 2*m ∧ step m a = 1) ∨
    (2*m ≤ a ∧ a < 3*m ∧ step m a = 2) ∨
    (m ≤ -a ∧ -a < 2*m ∧ step m a = -1) ∨
    (2*m ≤ -a ∧ -a < 3*m ∧ step m a = -2) := by
  rw [step]
  simp only [le_abs, abs_lt] at ha
  split_ifs <;> omega

/-- Each ternary zero sum is preserved, including lines with zero entries. -/
theorem step_sum {m a b c : ℤ} (hm : 0 < m) (hs : a + b + c = 0)
    (ha : a = 0 ∨ m ≤ |a| ∧ |a| < 3*m)
    (hb : b = 0 ∨ m ≤ |b| ∧ |b| < 3*m)
    (hc : c = 0 ∨ m ≤ |c| ∧ |c| < 3*m) :
    step m a + step m b + step m c = 0 := by
  replace ha := ranges hm ha
  replace hb := ranges hm hb
  replace hc := ranges hm hc
  omega

end Threshold

variable {I : Type*} [DecidableEq I] {f : (I → C) → ℤ}

/-- A minimum exists by well-ordering the positive integer magnitudes. -/
theorem FlatCircuit.exists_min_abs (hc : FlatCircuit (fun x => (f x : ℚ))) :
    ∃ y, f y ≠ 0 ∧ ∀ x, f x ≠ 0 → |f y| ≤ |f x| := by
  classical
  have h : ∃ n : ℕ, ∃ x, f x ≠ 0 ∧ (f x).natAbs = n := by
    by_contra! hn
    apply hc.2.1
    funext x
    have hz : f x = 0 := by
      by_contra hx
      exact hn _ x hx rfl
    exact Int.cast_eq_zero.mpr hz
  obtain ⟨y,hy,he⟩ := Nat.find_spec h
  refine ⟨y,hy,fun x hx => ?_⟩
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, he]
  exact Int.ofNat_le.mpr (Nat.find_min' h ⟨x,hx,rfl⟩)

open Threshold

/-- At a specified minimum the rounded solution agrees with f after
rescaling by m. The rational support condition propagates this identity
to every coordinate, making m a common integer divisor. -/
theorem FlatCircuit.min_eq_one (hc : FlatCircuit (fun x => (f x : ℚ)))
    (hp : ∀ d : ℤ, (∀ i, d ∣ f i) → IsUnit d)
    {m : ℤ} (hm : 0 < m) (he : ∃ y, |f y| = m)
    (hr : ∀ x, f x = 0 ∨ m ≤ |f x| ∧ |f x| < 3*m) : m = 1 := by
  let g := fun x => m * step m (f x)
  have hl : FlatLines (fun x => (g x : ℚ)) := by
    intro j x
    let p := fun t : C => Function.update x j t
    have hs : f (p 0) + f (p 1) + f (p 2) = 0 := by
      apply @Int.cast_injective ℚ _ _
      rw [Int.cast_add, Int.cast_add, Int.cast_zero]
      exact hc.1 j x
    have hg : g (p 0) + g (p 1) + g (p 2) = 0 := by
      dsimp only [g]
      rw [← mul_add, ← mul_add, step_sum hm hs (hr _) (hr _) (hr _), mul_zero]
    change (g (p 0) : ℚ) + g (p 1) + g (p 2) = 0
    exact_mod_cast hg
  obtain ⟨k,hk⟩ := hc.2.2 _ hl (by
    intro x hx
    have hz := Int.cast_eq_zero.mp hx
    simp [g, hz, step])
  obtain ⟨y,hy⟩ := he
  have hy' : g y = f y := step_min hm hy
  have hfy : (f y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (abs_pos.mp (hy.symm ▸ hm))
  have h1 : k = 1 := by
    apply mul_right_cancel₀ hfy
    rw [← hk y, hy', one_mul]
  have hd : ∀ x, m ∣ f x := by
    intro x
    refine ⟨step m (f x), ?_⟩
    have hh := hk x
    rw [h1, one_mul] at hh
    exact (Int.cast_injective hh).symm
  have hu := Int.isUnit_iff.mp (hp _ hd)
  omega

/-- Strict imbalance below three implies height at most two. -/
theorem FlatCircuit.height_le_two (hc : FlatCircuit (fun x => (f x : ℚ)))
    (hp : ∀ d : ℤ, (∀ i, d ∣ f i) → IsUnit d)
    (hr : ∀ x y, f y ≠ 0 → |f x| < 3 * |f y|) (x) : |f x| ≤ 2 := by
  obtain ⟨y,hy,hmin⟩ := hc.exists_min_abs
  have hm := hc.min_eq_one hp (abs_pos.mpr hy) ⟨y,rfl⟩ (by
    intro z
    by_cases hz : f z = 0
    · exact Or.inl hz
    · exact Or.inr ⟨hmin z hz,hr z y hy⟩)
  have hb := hr x y hy
  omega

/-- Extremal formulation. The upper endpoint is attained, and the
lower endpoint can even be any lower bound on nonzero magnitudes. -/
theorem FlatCircuit.height_le_two_of_bounds (hc : FlatCircuit (fun x => (f x : ℚ)))
    (hp : ∀ d : ℤ, (∀ i, d ∣ f i) → IsUnit d)
    {m H : ℤ} (hH : ∃ x, |f x| = H)
    (hb : ∀ x, f x = 0 ∨ m ≤ |f x| ∧ |f x| ≤ H)
    (hlt : H < 3*m) : H ≤ 2 := by
  obtain ⟨x,hx⟩ := hH
  rw [← hx]
  apply hc.height_le_two hp
  intro a b hne
  have hlo := ((hb b).resolve_left hne).1
  have hhi : |f a| ≤ H := by
    rcases hb a with ha | ha
    · rw [ha, abs_zero, ← hx]
      exact abs_nonneg _
    · exact ha.2
  omega

#print axioms Threshold.step_min
#print axioms Threshold.ranges
#print axioms Threshold.step_sum
#print axioms FlatCircuit.exists_min_abs
#print axioms FlatCircuit.min_eq_one
#print axioms FlatCircuit.height_le_two
#print axioms FlatCircuit.height_le_two_of_bounds
end TernaryAssembly
