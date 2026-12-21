import GCore

namespace GQ
open Finset
open scoped BigOperators

variable {q : ℕ} {I B : Type*}

def left (x : Grid q (Sum I B)) : Grid q I := fun i => x (.inl i)
def right (x : Grid q (Sum I B)) : Grid q B := fun b => x (.inr b)
def join (x : Grid q I) (y : Grid q B) : Grid q (Sum I B) := Sum.elim x y

@[simp] theorem left_join (x : Grid q I) (y : Grid q B) : left (join x y) = x := rfl
@[simp] theorem right_join (x : Grid q I) (y : Grid q B) : right (join x y) = y := rfl
@[simp] theorem join_left_right (x : Grid q (Sum I B)) : join (left x) (right x) = x := by
  funext j; cases j <;> rfl

variable [DecidableEq I] [DecidableEq B]

@[simp] theorem join_update_left (x : Grid q I) (y : Grid q B) (i : I) (t : Fin q) :
    join (Function.update x i t) y = Function.update (join x y) (.inl i) t := by
  funext j; cases j with
  | inl k =>
    by_cases h : k = i
    · subst k; simp [join]
    · simp [join, Function.update_of_ne h, Function.update_of_ne (show Sum.inl k ≠ Sum.inl i from fun hh => h (Sum.inl.inj hh))]
  | inr k => simp [join]

@[simp] theorem join_update_right (x : Grid q I) (y : Grid q B) (b : B) (t : Fin q) :
    join x (Function.update y b t) = Function.update (join x y) (.inr b) t := by
  funext j; cases j with
  | inl k => simp [join]
  | inr k =>
    by_cases h : k = b
    · subst k; simp [join]
    · simp [join, Function.update_of_ne h, Function.update_of_ne (show Sum.inr k ≠ Sum.inr b from fun hh => h (Sum.inr.inj hh))]

@[simp] theorem left_update_left (x : Grid q (Sum I B)) (i : I) (t : Fin q) :
    left (Function.update x (.inl i) t) = Function.update (left x) i t := by
  conv_lhs => rw [← join_left_right x]
  rw [← join_update_left, left_join]

@[simp] theorem right_update_left (x : Grid q (Sum I B)) (i : I) (t : Fin q) :
    right (Function.update x (.inl i) t) = right x := by
  conv_lhs => rw [← join_left_right x]
  rw [← join_update_left, right_join]

@[simp] theorem left_update_right (x : Grid q (Sum I B)) (b : B) (t : Fin q) :
    left (Function.update x (.inr b) t) = left x := by
  conv_lhs => rw [← join_left_right x]
  rw [← join_update_right, left_join]

@[simp] theorem right_update_right (x : Grid q (Sum I B)) (b : B) (t : Fin q) :
    right (Function.update x (.inr b) t) = Function.update (right x) b t := by
  conv_lhs => rw [← join_left_right x]
  rw [← join_update_right, right_join]

theorem lines_join_iff {S : Type*} [AddCommMonoid S] {f : Grid q (Sum I B) → S} :
    Lines f ↔ (∀ y, Lines (fun x => f (join x y))) ∧ (∀ x, Lines (fun y => f (join x y))) := by
  constructor
  · intro h
    constructor
    · intro y i x
      simp only [join_update_left]; exact h (.inl i) _
    · intro x i y
      simp only [join_update_right]; exact h (.inr i) _
  · rintro ⟨h₁,h₂⟩ (i|i) z
    · simpa only [join_update_left,join_left_right] using h₁ (right z) i (left z)
    · simpa only [join_update_right,join_left_right] using h₂ (left z) i (right z)

end GQ
