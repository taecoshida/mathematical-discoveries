import GCore

namespace GQ.Star
variable {q : ℕ} {R : Type*} [AddCommGroup R]
abbrev Letter (q : ℕ) := Fin q

def lift (a : Letter q) (f : Letter q → R) (x y : Letter q) : R :=
  if y = a then f x else if x = a then f y else if x = y then -f y else 0

theorem sum_x (a : Letter q) {f : Letter q → R} (hf : ∑ x, f x = 0)
    (y : Letter q) : ∑ x, lift a f x y = 0 := by
  by_cases h : y = a
  · simpa [lift,h] using hf
  have he (x : Letter q) : lift a f x y =
      (if x = a then f y else 0) + (if x = y then -f y else 0) := by
    by_cases k : x = a
    · simp [lift,h,k,Ne.symm h]
    simp [lift,h,k]
  simp [he, Finset.sum_add_distrib]

theorem sum_y (a : Letter q) {f : Letter q → R} (hf : ∑ x, f x = 0)
    (x : Letter q) : ∑ y, lift a f x y = 0 := by
  by_cases h : x = a
  · subst x
    have he (y : Letter q) : lift a f a y = f y := by by_cases k : y = a <;> simp [lift,k]
    simpa only [he] using hf
  have he (y : Letter q) : lift a f x y =
      (if y = a then f x else 0) + (if y = x then -f x else 0) := by
    by_cases k : y = a
    · simp [lift,k,Ne.symm h]
    by_cases l : y = x
    · simp [lift,l,h]
    simp [lift,h,k,l,Ne.symm l]
  simp [he, Finset.sum_add_distrib]

theorem transverse (a : Letter q) {f : Letter q → Letter q → R}
    (hf : ∀ x, ∑ t, f t x = 0) (x y : Letter q) :
    ∑ t, lift a (f t) x y = 0 := by
  by_cases h : y = a <;> by_cases k : x = a <;> by_cases l : x = y <;>
    simp [lift,h,k,l,Finset.sum_neg_distrib,hf]

theorem pair_sum {g : Letter q → R} {a b : Letter q} (h : a ≠ b)
    (hg : ∑ x, g x = 0) (hs : ∀ x, x ≠ a → x ≠ b → g x = 0) :
    g a = -g b := by
  have he (x : Letter q) : g x = (if x = a then g a else 0) + (if x = b then g b else 0) := by
    by_cases k : x = a
    · simp [k,h]
    by_cases l : x = b
    · simp [l,h.symm]
    simp [k,l,hs x k l]
  apply eq_neg_of_add_eq_zero_left
  conv at hg => lhs; arg 2; ext x; rw [he x]
  simpa [Finset.sum_add_distrib] using hg

theorem recover (a : Letter q) {g : Letter q → Letter q → R}
    (hx : ∀ y, ∑ x, g x y = 0) (hy : ∀ x, ∑ y, g x y = 0)
    (hs : ∀ x y, y ≠ a → x ≠ a → x ≠ y → g x y = 0) :
    g = lift a (fun x => g x a) := by
  funext x y
  by_cases h : y = a
  · simp [lift,h]
  have hd := pair_sum h (hy y) (fun t ht hu => hs y t hu h ht.symm)
  by_cases k : x = a
  · have hz := pair_sum (Ne.symm h) (hx y) (fun t ht hu => hs t y h ht hu)
    simp [lift,k,h,hz,hd]
  by_cases l : x = y
  · simp [lift,l,h,hd]
  simp [lift,k,h,l,hs x y h k l]

end GQ.Star
