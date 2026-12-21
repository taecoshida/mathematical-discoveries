import QCore
import Mathlib.Tactic.Abel
set_option linter.unnecessarySeqFocus false
namespace Q4

variable {I R X Y : Type*}

def restrict (p : Grid (Option I)) : Grid I := fun i => p (some i)

def extend (x : Grid I) (t : Fin 4) : Grid (Option I)
  | none => t
  | some i => x i

@[simp] theorem restrict_extend (x : Grid I) (t : Fin 4) :
    restrict (extend x t) = x := rfl

@[simp] theorem extend_none (x : Grid I) (t : Fin 4) : extend x t none = t := rfl

@[simp] theorem extend_restrict (p : Grid (Option I)) :
    extend (restrict p) (p none) = p := by
  funext i
  cases i <;> rfl

def layer [AddCommGroup R] (F H : Grid I → R) (p : Grid (Option I)) : R :=
  if p none = 0 then F (restrict p)
  else if p none = 1 then - H (restrict p)
  else if p none = 2 then H (restrict p) - F (restrict p)
  else 0

@[simp] theorem layer_zero [AddCommGroup R] (F H : Grid I → R) (x : Grid I) :
    layer F H (extend x 0) = F x := by simp [layer]

@[simp] theorem layer_one [AddCommGroup R] (F H : Grid I → R) (x : Grid I) :
    layer F H (extend x 1) = - H x := by simp [layer]

@[simp] theorem layer_two [AddCommGroup R] (F H : Grid I → R) (x : Grid I) :
    layer F H (extend x 2) = H x - F x := by simp [layer]

@[simp] theorem layer_three [AddCommGroup R] (F H : Grid I → R) (x : Grid I) :
    layer F H (extend x 3) = 0 := by simp [layer]

variable [DecidableEq I]

theorem update_none (p : Grid (Option I)) (t : Fin 4) :
    Function.update p none t = extend (restrict p) t := by
  funext i
  cases i <;> simp [extend, restrict, Function.update]

theorem update_some (p : Grid (Option I)) (i : I) (t : Fin 4) :
    Function.update p (some i) t = extend (Function.update (restrict p) i t) (p none) := by
  funext j
  cases j with
  | none => simp [extend, Function.update]
  | some j =>
    by_cases hj : j = i
    · subst j; simp [extend]
    · simp [extend, restrict, Function.update_of_ne, hj]

theorem layer_lines [AddCommGroup R] (F H : Grid I → R)
    (hF : Lines F) (hH : Lines H) : Lines (layer F H) := by
  intro i p
  cases i with
  | none => simp only [update_none, layer_zero, layer_one, layer_two, layer_three]; abel
  | some i =>
    simp only [update_some]
    have hcases : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
    rcases hcases (p none) with ha | ha | ha | ha <;> rw [ha]
    · simp only [layer_zero]; exact hF i (restrict p)
    · simp only [layer_one]; rw [← neg_add, ← neg_add, ← neg_add, hH i (restrict p), neg_zero]
    · simp only [layer_two]
      have hh := hH i (restrict p)
      have hf := hF i (restrict p)
      calc
        _ = (H (Function.update (restrict p) i 0) + H (Function.update (restrict p) i 1) +
          H (Function.update (restrict p) i 2) + H (Function.update (restrict p) i 3)) -
          (F (Function.update (restrict p) i 0) + F (Function.update (restrict p) i 1) +
          F (Function.update (restrict p) i 2) + F (Function.update (restrict p) i 3)) := by abel
        _ = 0 := by rw [hh, hf, sub_zero]
    · simp [layer_three]

theorem slice_lines [AddCommGroup R] (g : Grid (Option I) → R)
    (hg : Lines g) (t : Fin 4) : Lines (fun x => g (extend x t)) := by
  intro j x
  simpa only [update_some, restrict_extend, extend_none] using hg (some j) (extend x t)

theorem layer_decompose {F H : Grid I → ℚ} {g : Grid (Option I) → ℚ}
    (hg : Lines g) (hs : Supported (layer F H) g) :
    ∃ f h : Grid I → ℚ, Lines f ∧ Lines h ∧ Supported F f ∧ Supported H h ∧
      (∀ x, F x = H x → f x = h x) ∧ g = layer f h := by
  let f : Grid I → ℚ := fun x => g (extend x 0)
  let h : Grid I → ℚ := fun x => - g (extend x 1)
  have hfl : Lines f := slice_lines g hg 0
  have hhl : Lines h := by
    intro j x
    have hh := slice_lines g hg 1 j x
    dsimp [h]
    rw [← neg_add, ← neg_add, ← neg_add, hh, neg_zero]
  have hfs : Supported F f := by
    intro x hx
    dsimp [f]
    apply hs
    simpa using hx
  have hhs : Supported H h := by
    intro x hx
    dsimp [h]
    rw [hs _ (by simp [hx]), neg_zero]
  have hz3 (x : Grid I) : g (extend x 3) = 0 := hs _ (layer_three F H x)
  have hz2 (x : Grid I) : g (extend x 2) = h x - f x := by
    have hg' := hg none (extend x 0)
    simp only [update_none, restrict_extend, hz3, add_zero] at hg'
    dsimp [f, h]
    linarith
  refine ⟨f, h, hfl, hhl, hfs, hhs, ?_, ?_⟩
  · intro x hx
    have h0 := hs (extend x 2) (by simp [hx])
    rw [hz2] at h0
    linarith
  · funext p
    rw [← extend_restrict p]
    generalize p none = a
    fin_cases a
    · simp [f]
    · simp [h]
    · change g (extend (restrict p) 2) = layer f h (extend (restrict p) 2)
      rw [hz2, layer_two]
    · change g (extend (restrict p) 3) = layer f h (extend (restrict p) 3)
      rw [hz3, layer_three]

theorem layer_circuit {F H : Grid I → ℚ}
    (hlF : Lines F) (hlH : Lines H) (hn : F ≠ 0)
    (hmatch : ∀ x, F x ≠ 0 → H x ≠ 0 → F x = H x)
    (hpair : ∀ f h : Grid I → ℚ, Lines f → Lines h →
      Supported F f → Supported H h →
      (∀ x, F x ≠ 0 → H x ≠ 0 → f x = h x) →
      ∃ k : ℚ, (∀ x, f x = k * F x) ∧ (∀ x, h x = k * H x)) :
    Circuit (layer F H) := by
  refine ⟨layer_lines F H hlF hlH, ?_, ?_⟩
  · intro h
    apply hn
    funext x
    have hx := congrFun h (extend x 0)
    simpa using hx
  · intro g hg hs
    obtain ⟨f,h,hfl,hhl,hfs,hhs,he,hg'⟩ := layer_decompose hg hs
    obtain ⟨k,hf,hh⟩ := hpair f h hfl hhl hfs hhs
      (fun x hx hy => he x (hmatch x hx hy))
    refine ⟨k, fun p => ?_⟩
    rw [hg', ← extend_restrict p]
    generalize p none = a
    fin_cases a <;> simp [hf, hh, mul_sub]

omit [DecidableEq I] in theorem layer_magnitudes {F H : Grid I → ℤ} {w : Y → ℤ}
    (hFm : Magnitudes F w)
    (hHm : ∀ x, H x = 0 ∨ ∃ y, |H x| = |w y|)
    (hmatch : ∀ x, F x ≠ 0 → H x ≠ 0 → F x = H x) :
    Magnitudes (layer F H) w := by
  refine ⟨?_, ?_⟩
  · intro p
    rw [← extend_restrict p]
    generalize p none = a
    fin_cases a
    · change layer F H (extend (restrict p) 0) = 0 ∨ _
      rw [layer_zero]; exact hFm.1 _
    · change layer F H (extend (restrict p) 1) = 0 ∨ _
      rw [layer_one]; simpa [abs_neg] using hHm (restrict p)
    · change layer F H (extend (restrict p) 2) = 0 ∨ _
      rw [layer_two]
      by_cases hf : F (restrict p) = 0
      · simpa [hf] using hHm (restrict p)
      by_cases hh : H (restrict p) = 0
      · simpa [hh, abs_neg] using hFm.1 (restrict p)
      · left; rw [← hmatch _ hf hh, sub_self]
    · simp
  · intro y
    obtain ⟨x,hx⟩ := hFm.2 y
    exact ⟨extend x 0, by simpa using hx⟩

theorem primitive_of_magnitudes {f : X → ℤ} {w : Y → ℤ}
    (hm : Magnitudes f w) (hp : Primitive w) : Primitive f := by
  intro d hd
  apply hp
  intro y
  obtain ⟨x,hx⟩ := hm.2 y
  have h := hd x
  by_cases hf : 0 ≤ f x <;> by_cases hw : 0 ≤ w y
  · rw [abs_of_nonneg hf, abs_of_nonneg hw] at hx
    rwa [hx] at h
  · rw [abs_of_nonneg hf, abs_of_nonpos (le_of_not_ge hw)] at hx
    rw [hx, dvd_neg] at h
    exact h
  · rw [abs_of_nonpos (le_of_not_ge hf), abs_of_nonneg hw] at hx
    have h' : d ∣ -(f x) := dvd_neg.mpr h
    rwa [hx] at h'
  · rw [abs_of_nonpos (le_of_not_ge hf), abs_of_nonpos (le_of_not_ge hw)] at hx
    have he : f x = w y := neg_injective hx
    rwa [he] at h

omit [DecidableEq I] in theorem layer_primitive {F H : Grid I → ℤ} {w : Y → ℤ}
    (hm : Magnitudes (layer F H) w) (hp : Primitive w) : Primitive (layer F H) :=
  primitive_of_magnitudes hm hp

omit [DecidableEq I] in theorem rat_layer {F H : Grid I → ℤ} :
    (fun p => ((layer (R := ℤ) F H p : ℤ) : ℚ)) = layer (R := ℚ) (fun x => (F x : ℚ)) (fun x => (H x : ℚ)) := by
  funext p
  rw [← extend_restrict p]
  generalize p none = a
  fin_cases a <;> simp

theorem layer_profile {F H : Grid I → ℤ} {w : Y → ℤ} {m top : ℤ}
    (hF : Lines F) (hH : Lines H) (hc : Circuit
      (layer (fun x => (F x : ℚ)) (fun x => (H x : ℚ))))
    (hm : Magnitudes (layer F H) w) (hp : Primitive w)
    (hmin : ∃ y, |w y| = m) (hmax : ∃ y, |w y| = top)
    (hb : ∀ y, m ≤ |w y| ∧ |w y| ≤ top) :
    Profile m top (layer F H) := by
  refine ⟨layer_lines F H hF hH, by rwa [rat_layer], primitive_of_magnitudes hm hp, ?_, ?_, ?_⟩
  · obtain ⟨y,hy⟩ := hmin
    obtain ⟨x,hx⟩ := hm.2 y
    exact ⟨x,hx.trans hy⟩
  · obtain ⟨y,hy⟩ := hmax
    obtain ⟨x,hx⟩ := hm.2 y
    exact ⟨x,hx.trans hy⟩
  · intro x
    rcases hm.1 x with hx | ⟨y,hy⟩
    · exact Or.inl hx
    · exact Or.inr (hy ▸ hb y)

#print axioms layer_lines
#print axioms slice_lines
#print axioms layer_decompose
#print axioms layer_circuit
#print axioms layer_magnitudes
#print axioms primitive_of_magnitudes
#print axioms layer_profile

end Q4
