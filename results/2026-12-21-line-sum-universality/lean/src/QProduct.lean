import QCore

namespace Q4
open Finset
open scoped BigOperators

variable {I B R : Type*}

def left (x : Grid (Sum I B)) : Grid I := fun i => x (.inl i)
def right (x : Grid (Sum I B)) : Grid B := fun b => x (.inr b)
def join (x : Grid I) (y : Grid B) : Grid (Sum I B) := Sum.elim x y

@[simp] theorem left_join (x : Grid I) (y : Grid B) : left (join x y) = x := rfl
@[simp] theorem right_join (x : Grid I) (y : Grid B) : right (join x y) = y := rfl
@[simp] theorem join_left_right (x : Grid (Sum I B)) : join (left x) (right x) = x := by
  funext j; cases j <;> rfl

variable [DecidableEq I] [DecidableEq B]

@[simp] theorem join_update_left (x : Grid I) (y : Grid B) (i : I) (t : Fin 4) :
    join (Function.update x i t) y = Function.update (join x y) (.inl i) t := by
  funext j; cases j with
  | inl k =>
    by_cases h : k = i
    · subst k; simp [join]
    · simp [join, Function.update_of_ne h, Function.update_of_ne (show Sum.inl k ≠ Sum.inl i from fun hh => h (Sum.inl.inj hh))]
  | inr k => simp [join]

@[simp] theorem join_update_right (x : Grid I) (y : Grid B) (b : B) (t : Fin 4) :
    join x (Function.update y b t) = Function.update (join x y) (.inr b) t := by
  funext j; cases j with
  | inl k => simp [join]
  | inr k =>
    by_cases h : k = b
    · subst k; simp [join]
    · simp [join, Function.update_of_ne h, Function.update_of_ne (show Sum.inr k ≠ Sum.inr b from fun hh => h (Sum.inr.inj hh))]

@[simp] theorem left_update_left (x : Grid (Sum I B)) (i : I) (t : Fin 4) :
    left (Function.update x (.inl i) t) = Function.update (left x) i t := by
  conv_lhs => rw [← join_left_right x]
  rw [← join_update_left, left_join]

@[simp] theorem right_update_left (x : Grid (Sum I B)) (i : I) (t : Fin 4) :
    right (Function.update x (.inl i) t) = right x := by
  conv_lhs => rw [← join_left_right x]
  rw [← join_update_left, right_join]

@[simp] theorem left_update_right (x : Grid (Sum I B)) (b : B) (t : Fin 4) :
    left (Function.update x (.inr b) t) = left x := by
  conv_lhs => rw [← join_left_right x]
  rw [← join_update_right, left_join]

@[simp] theorem right_update_right (x : Grid (Sum I B)) (b : B) (t : Fin 4) :
    right (Function.update x (.inr b) t) = Function.update (right x) b t := by
  conv_lhs => rw [← join_left_right x]
  rw [← join_update_right, right_join]

section Pair
variable [CommRing R]
def pair (lo hi t : Fin 4) : R := if t = lo then 1 else if t = hi then -1 else 0

@[simp] theorem pair_lo (lo hi : Fin 4) : (pair lo hi lo : R) = 1 := by simp [pair]
theorem pair_hi {lo hi : Fin 4} (h : lo ≠ hi) : (pair lo hi hi : R) = -1 := by simp [pair, Ne.symm h]
theorem pair_else {lo hi t : Fin 4} (h₁ : t ≠ lo) (h₂ : t ≠ hi) : (pair lo hi t : R) = 0 := by simp [pair, h₁,h₂]
theorem pair_sum {lo hi : Fin 4} (hne : lo ≠ hi) :
    (pair lo hi 0 : R) + pair lo hi 1 + pair lo hi 2 + pair lo hi 3 = 0 := by
  fin_cases lo <;> fin_cases hi <;> simp_all [pair]

@[simp] theorem pair_mul_pair {lo hi t : Fin 4} [Nontrivial R] (h : (pair lo hi t : R) ≠ 0) :
    (pair lo hi t : R) * pair lo hi t = 1 := by
  unfold pair at *
  split_ifs at * <;> simp_all
end Pair

section Box
variable [Fintype B] [CommRing R]
def box (lo hi x : Grid B) : R := ∏ b, pair (lo b) (hi b) (x b)

omit [DecidableEq B] in
@[simp] theorem box_at_lo (lo hi : Grid B) : (box lo hi lo : R) = 1 := by
  simp [box]

theorem box_update (lo hi x : Grid B) (b : B) (t : Fin 4) :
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

theorem box_lines (lo hi : Grid B) (hne : ∀ b, lo b ≠ hi b) :
    Lines (fun x => (box lo hi x : R)) := by
  intro b x
  simp only [box_update, ← add_mul, pair_sum (hne b), zero_mul]

omit [DecidableEq B] in
theorem box_zero [NoZeroDivisors R] [Nontrivial R] {lo hi x : Grid B} :
    (box lo hi x : R) = 0 ↔ ∃ b, x b ≠ lo b ∧ x b ≠ hi b := by
  unfold box
  rw [Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and]
  apply exists_congr
  intro b
  unfold pair
  split_ifs <;> simp_all

omit [DecidableEq B] in
theorem box_mul_box [NoZeroDivisors R] [Nontrivial R] {lo hi x : Grid B}
    (h : (box lo hi x : R) ≠ 0) : (box lo hi x : R) * box lo hi x = 1 := by
  unfold box at *
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro b hb
  exact pair_mul_pair ((Finset.prod_ne_zero_iff.mp h) b hb)

omit [DecidableEq B] in
theorem box_abs (lo hi x : Grid B) : (box lo hi x : ℤ) = 0 ∨ |(box lo hi x : ℤ)| = 1 := by
  by_cases h : (box lo hi x : ℤ) = 0
  · exact Or.inl h
  · refine Or.inr ?_
    have hh := box_mul_box h
    have h2 : (box lo hi x : ℤ)^2 = 1 := by simpa [pow_two] using hh
    rcases sq_eq_one_iff.mp h2 with h2 | h2 <;> simp [h2]
end Box

section Tensor
variable [CommRing R]
def tensor (f : Grid I → R) (h : Grid B → R) (x : Grid (Sum I B)) : R :=
  f (left x) * h (right x)

omit [DecidableEq I] [DecidableEq B] in
@[simp] theorem tensor_join (f : Grid I → R) (h : Grid B → R) (x : Grid I) (y : Grid B) :
    tensor f h (join x y) = f x * h y := rfl

theorem tensor_lines {f : Grid I → R} {h : Grid B → R} (hf : Lines f) (hh : Lines h) :
    Lines (tensor f h) := by
  intro j x
  cases j with
  | inl i => simp only [tensor,left_update_left,right_update_left,← add_mul, hf i (left x),zero_mul]
  | inr b => simp only [tensor,left_update_right,right_update_right,← mul_add, hh b (right x),mul_zero]
end Tensor


section Span

theorem pair_span (lo hi : Fin 4) (hne : lo ≠ hi) (h : Fin 4 → ℚ)
    (hl : h 0 + h 1 + h 2 + h 3 = 0) (hs : ∀ t, t ≠ lo → t ≠ hi → h t = 0)
    (t : Fin 4) : h t = h lo * pair lo hi t := by
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have h3 := hs 3
  have hneg : h hi = -h lo := by
    fin_cases lo <;> fin_cases hi <;> simp_all <;> linarith
  by_cases ht : t = lo
  · subst t; simp
  · by_cases ht' : t = hi
    · subst t; rw [pair_hi hne, hneg, mul_neg_one]
    · rw [hs _ ht ht', pair_else ht ht', mul_zero]

variable [Fintype B] [CommRing R]

theorem tensor_span (f : Grid I → R) (lo hi : Grid B)
    (hne : ∀ b, lo b ≠ hi b)
    (g : Grid (Sum I B) → ℚ) (hl : Lines g)
    (hs : Supported (tensor f (box lo hi)) g) :
    ∃ z : Grid I → ℚ, Lines z ∧ Supported f z ∧ g = tensor z (box lo hi) := by
  classical
  let z := fun a : Grid I => g (join a lo)
  refine ⟨z, ?_, ?_, ?_⟩
  · intro i a
    simp only [z, join_update_left]
    exact hl (Sum.inl i) (join a lo)
  · intro a ha
    apply hs
    simp [tensor_join,ha]
  · have rel (a : Grid I) (y : Grid B) (b : B) (t : Fin 4) :
        g (join a (Function.update y b t)) =
          g (join a (Function.update y b (lo b))) * pair (lo b) (hi b) t := by
      apply pair_span (lo b) (hi b) (hne b) (fun t => g (join a (Function.update y b t)))
      · simpa only [join_update_right] using hl (Sum.inr b) (join a y)
      · intro t h₁ h₂
        apply hs
        simp only [tensor_join,box_update,pair_else h₁ h₂, zero_mul, mul_zero]
    funext x
    let a := left x
    let y := right x
    have hx : join a y = x := join_left_right x
    change g x = z a * box lo hi y
    rw [← hx]
    -- Starting at the low corner, update one coordinate at a time.
    let u (s : Finset B) : Grid B := fun b => if b ∈ s then y b else lo b
    have hu (s : Finset B) :
        g (join a (u s)) = z a * ∏ b ∈ s, pair (lo b) (hi b) (y b) := by
      induction s using Finset.induction_on with
      | empty =>
        have hu0 : u ∅ = lo := by funext b; simp [u]
        simp [hu0,z]
      | @insert b s hb ih =>
        have hui : u (insert b s) = Function.update (u s) b (y b) := by
          funext j
          by_cases hj : j = b
          · subst j; simp [u]
          · simp [u, hj]
        have hul : Function.update (u s) b (lo b) = u s := by
          have h0 : u s b = lo b := by simp [u,hb]
          rw [← h0, Function.update_eq_self]
        rw [hui, rel, hul, ih, Finset.prod_insert hb]
        ring
    have huf : u Finset.univ = y := by funext b; simp [u]
    simpa only [huf, box] using hu Finset.univ

end Span


section Signs
variable [Fintype B] [CommRing R] [NoZeroDivisors R] [Nontrivial R]

omit [DecidableEq B] [NoZeroDivisors R] in theorem pair_ne_zero {lo hi t : Fin 4}
    (h : t = lo ∨ t = hi) : (pair lo hi t : R) ≠ 0 := by
  unfold pair
  split_ifs <;> simp_all

omit [DecidableEq B] in theorem box_ne_zero {lo hi x : Grid B}
    (h : ∀ b, x b = lo b ∨ x b = hi b) : (box lo hi x : R) ≠ 0 := by
  intro hz
  obtain ⟨b,h1,h2⟩ := box_zero.mp hz
  exact (h b).elim h1 h2

omit [DecidableEq B] in theorem box_support {lo hi x : Grid B}
    (h : (box lo hi x : R) ≠ 0) : ∀ b, x b = lo b ∨ x b = hi b := by
  intro b
  by_contra hn
  push Not at hn
  exact h (box_zero.mpr ⟨b,hn⟩)

omit [DecidableEq B] [NoZeroDivisors R] in theorem box_cross_constant {lo hi lo' hi' x y : Grid B}
    (hx : ∀ b, x b = lo b ∨ x b = hi b) (hy : ∀ b, y b = lo b ∨ y b = hi b)
    (hc : ∀ b, (lo b = lo' b ∧ hi b = hi' b) ∨ x b = y b) :
    (box lo hi x : R) * box lo' hi' x = box lo hi y * box lo' hi' y := by
  unfold box
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro b _
  rcases hc b with ⟨hlo,hhi⟩ | he
  · rw [← hlo, ← hhi, pair_mul_pair (pair_ne_zero (hx b)), pair_mul_pair (pair_ne_zero (hy b))]
  · rw [he]

omit [DecidableEq B] in theorem box_cross_match {lo hi lo' hi' x y : Grid B}
    (s t : R)
    (hx : ∀ b, x b = lo b ∨ x b = hi b) (hy : ∀ b, y b = lo b ∨ y b = hi b)
    (hx' : ∀ b, x b = lo' b ∨ x b = hi' b) (hy' : ∀ b, y b = lo' b ∨ y b = hi' b)
    (hc : ∀ b, (lo b = lo' b ∧ hi b = hi' b) ∨ x b = y b)
    (hm : s * box lo hi y = t * box lo' hi' y) :
    s * box lo hi x = t * box lo' hi' x := by
  have hconst : (box lo hi x : R) * box lo' hi' x = box lo hi y * box lo' hi' y :=
    box_cross_constant hx hy hc
  have hsqx : (box lo' hi' x : R) * box lo' hi' x = 1 := box_mul_box (box_ne_zero hx')
  have hsqy : (box lo' hi' y : R) * box lo' hi' y = 1 := box_mul_box (box_ne_zero hy')
  calc
    s * box lo hi x = s * box lo hi x * (box lo' hi' x * box lo' hi' x) := by rw [hsqx,mul_one]
    _ = s * ((box lo hi x : R) * box lo' hi' x) * box lo' hi' x := by ring
    _ = s * ((box lo hi y : R) * box lo' hi' y) * box lo' hi' x := by rw [hconst]
    _ = (s * box lo hi y) * box lo' hi' y * box lo' hi' x := by ring
    _ = t * box lo' hi' y * box lo' hi' y * box lo' hi' x := by rw [hm]
    _ = t * (box lo' hi' y * box lo' hi' y) * box lo' hi' x := by ring
    _ = t * box lo' hi' x := by rw [hsqy,mul_one]
end Signs

theorem pair_cast (lo hi t : Fin 4) : ((pair lo hi t : ℤ) : ℚ) = pair lo hi t := by
  unfold pair
  split_ifs <;> norm_num

omit [DecidableEq B] in theorem box_cast [Fintype B] (lo hi x : Grid B) :
    ((box lo hi x : ℤ) : ℚ) = box lo hi x := by
  unfold box
  rw [Int.cast_prod]
  simp only [pair_cast]

omit [DecidableEq I] [DecidableEq B] in theorem tensor_cast (f : Grid I → ℤ) (h : Grid B → ℤ) (x : Grid (Sum I B)) :
    ((tensor f h x : ℤ) : ℚ) = tensor (fun a => (f a : ℚ)) (fun y => (h y : ℚ)) x := by
  simp [tensor]

section BoxSpan
variable [Fintype B] [CommRing R]

theorem box_span (lo hi : Grid B) (hne : ∀ b, lo b ≠ hi b)
    (g : Grid B → ℚ) (hg : Lines g) (hs : Supported (fun x => (box lo hi x : R)) g) :
    ∃ c : ℚ, ∀ x, g x = c * box lo hi x := by
  classical
  refine ⟨g lo,?_⟩
  intro y
  have rel (x : Grid B) (b : B) (t : Fin 4) :
      g (Function.update x b t) = g (Function.update x b (lo b)) * pair (lo b) (hi b) t := by
    apply pair_span (lo b) (hi b) (hne b) (fun t => g (Function.update x b t))
    · exact hg b x
    · intro t h₁ h₂
      apply hs
      simp only [box_update,pair_else h₁ h₂, zero_mul]
  let u (s : Finset B) : Grid B := fun b => if b ∈ s then y b else lo b
  have hu (s : Finset B) :
      g (u s) = g lo * ∏ b ∈ s, pair (lo b) (hi b) (y b) := by
    induction s using Finset.induction_on with
    | empty =>
      have h0 : u ∅ = lo := by funext b; simp [u]
      simp [h0]
    | @insert b s hb ih =>
      have h1 : u (insert b s) = Function.update (u s) b (y b) := by
        funext j
        by_cases hj : j = b
        · subst j; simp [u]
        · simp [u,hj]
      have h2 : Function.update (u s) b (lo b) = u s := by
        have h0 : u s b = lo b := by simp [u,hb]
        rw [← h0, Function.update_eq_self]
      rw [h1,rel,h2,ih,Finset.prod_insert hb]
      ring
  have huf : u Finset.univ = y := by funext b; simp [u]
  simpa only [huf,box] using hu Finset.univ
end BoxSpan

end Q4
