import GStarGate
import QProduct
namespace GQ.Star
open Finset
variable {q : ℕ} {B R : Type*} [DecidableEq B]
section Pair
variable [CommRing R]
def pair (lo hi t : Fin q) : R := if t = lo then 1 else if t = hi then -1 else 0

@[simp] theorem pair_lo (lo hi : Fin q) : (pair lo hi lo : R) = 1 := by simp [pair]
theorem pair_hi {lo hi : Fin q} (h : lo ≠ hi) : (pair lo hi hi : R) = -1 := by simp [pair, Ne.symm h]
theorem pair_else {lo hi t : Fin q} (h₁ : t ≠ lo) (h₂ : t ≠ hi) : (pair lo hi t : R) = 0 := by simp [pair, h₁,h₂]
theorem box_pair_sum {lo hi : Fin q} (hne : lo ≠ hi) :
    ∑ t, (pair lo hi t : R) = 0 := by
  have e (t : Fin q) : (pair lo hi t : R) =
    (if t=lo then 1 else 0) + (if t=hi then -1 else 0) := by
    by_cases h : t = lo <;> by_cases k : t = hi <;> simp_all [pair]
  simp [e, Finset.sum_add_distrib]

@[simp] theorem pair_mul_pair {lo hi t : Fin q} [Nontrivial R] (h : (pair lo hi t : R) ≠ 0) :
    (pair lo hi t : R) * pair lo hi t = 1 := by
  unfold pair at *
  split_ifs at * <;> simp_all
end Pair

section Box
variable [Fintype B] [CommRing R]
def box (lo hi x : Grid q B) : R := ∏ b, pair (lo b) (hi b) (x b)

omit [DecidableEq B] in
@[simp] theorem box_at_lo (lo hi : Grid q B) : (box lo hi lo : R) = 1 := by
  simp [box]

theorem box_update (lo hi x : Grid q B) (b : B) (t : Fin q) :
    (box lo hi (Function.update x b t) : R) =
      pair (lo b) (hi b) t * ∏ j ∈ (Finset.univ.erase b), pair (lo j) (hi j) (x j) := by
  unfold box
  classical
  have he : (fun j => (pair (lo j) (hi j) (Function.update x b t j) : R)) =
      Function.update (fun j => pair (lo j) (hi j) (x j)) b (pair (lo b) (hi b) t) := by
    funext j
    by_cases hj : j = b
    · subst j; simp
    · simp [Function.update_of_ne hj]
  rw [he, Finset.prod_update_of_mem (Finset.mem_univ b), Finset.sdiff_singleton_eq_erase]

theorem box_lines (lo hi : Grid q B) (hne : ∀ b, lo b ≠ hi b) :
    Lines (fun x => (box lo hi x : R)) := by
  intro b x
  simp only [box_update, ← Finset.sum_mul, box_pair_sum (hne b), zero_mul]

omit [DecidableEq B] in
theorem box_zero [NoZeroDivisors R] [Nontrivial R] {lo hi x : Grid q B} :
    (box lo hi x : R) = 0 ↔ ∃ b, x b ≠ lo b ∧ x b ≠ hi b := by
  unfold box
  rw [Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and]
  apply exists_congr
  intro b
  unfold pair
  split_ifs <;> simp_all

omit [DecidableEq B] in
theorem box_mul_box [NoZeroDivisors R] [Nontrivial R] {lo hi x : Grid q B}
    (h : (box lo hi x : R) ≠ 0) : (box lo hi x : R) * box lo hi x = 1 := by
  unfold box at *
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro b hb
  exact pair_mul_pair ((Finset.prod_ne_zero_iff.mp h) b hb)

omit [DecidableEq B] in
theorem box_abs (lo hi x : Grid q B) : (box lo hi x : ℤ) = 0 ∨ |(box lo hi x : ℤ)| = 1 := by
  by_cases h : (box lo hi x : ℤ) = 0
  · exact Or.inl h
  · refine Or.inr ?_
    have hh := box_mul_box h
    have h2 : (box lo hi x : ℤ)^2 = 1 := by simpa [pow_two] using hh
    rcases sq_eq_one_iff.mp h2 with h2 | h2 <;> simp [h2]
end Box
theorem signed_box_span {I : Type*} [Fintype I] [DecidableEq I] (lo hi : Grid q I)
    (he : ∀ i, lo i ≠ hi i) (g : Grid q I → ℚ) (hl : Lines g)
    (hs : Q4.Supported (box (R := ℤ) lo hi) g) (x : Grid q I) :
    g x = g lo * (box lo hi x : ℚ) := by
  let f := fun y => g y - g lo * (box lo hi y : ℚ)
  have hf : Lines f := by
    intro i y
    simp only [f, Finset.sum_sub_distrib, ← Finset.mul_sum, hl i y, box_lines (R := ℚ) lo hi he i y, mul_zero, sub_zero]
  have hu (y : Grid q I) (i : I) (ha : y i ≠ lo i) (hb : y i ≠ hi i) : f y = 0 := by
    have e : (box lo hi y : ℤ) = 0 := box_zero.mpr ⟨i,ha,hb⟩
    have d : (box lo hi y : ℚ) = 0 := box_zero.mpr ⟨i,ha,hb⟩
    simp [f, hs y e, d]
  have vanish (s : Finset I) (y : Grid q I) (hy : ∀ i ∉ s, y i = lo i) : f y = 0 := by
    induction s using Finset.induction_on generalizing y with
    | empty =>
      have h : y = lo := funext (fun i => hy i (by simp))
      simp [h,f]
    | @insert i s _ ih =>
      have h0 : f (Function.update y i (lo i)) = 0 := by
        apply ih
        intro a ha
        by_cases h : a = i
        · subst a; simp
        · rw [Function.update_of_ne h]
          exact hy a (by simp [h,ha])
      by_cases h : y i = lo i
      · rwa [← h, Function.update_eq_self] at h0
      by_cases h' : y i = hi i
      · have sum : ∑ t : Fin q, f (Function.update y i t) = 0 := by
          exact hf i y
        rw [Finset.sum_eq_single_of_mem (y i) (Finset.mem_univ _), Function.update_eq_self] at sum
        · exact sum
        · intro t _ ht
          by_cases htl : t = lo i
          · rwa [htl]
          · exact hu _ i (by simpa using htl) (by simpa [h'] using ht)
      · exact hu y i h h'
  exact sub_eq_zero.mp (vanish Finset.univ x (by simp))

end GQ.Star
