import BoxSpan

/-! Exact evaluation of the D1 block encoding by masks of surviving colors. -/
namespace LRBox
variable {R : Type*} [CommRing R]

def mask (x : Q) : Finset C :=
  Finset.univ.filter (fun i => x.1 ≠ i ∧ x.2.1 ≠ i ∧ x.2.2.1 ≠ i ∧ x.2.2.2 ≠ i)

theorem mem_mask {x : Q} {i : C} : i ∈ mask x ↔
    x.1 ≠ i ∧ x.2.1 ≠ i ∧ x.2.2.1 ≠ i ∧ x.2.2.2 ≠ i := by simp [mask]

theorem mask_size (x : Q) : (mask x).card ≤ 2 := by
  have h : mask x ⊂ Finset.univ :=
    (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
      ⟨x.1, Finset.mem_univ _, fun hx => (mem_mask.mp hx).1 rfl⟩
  have hk := Finset.card_lt_card h
  rw [Finset.card_fin] at hk
  omega

def Sign (r : R) : Prop := r = 1 ∨ r = -1

theorem Sign.mul {r s : R} (hr : Sign r) (hs : Sign s) : Sign (r * s) := by
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> simp [Sign]

private theorem v_sign {i t : C} (h : t ≠ i) : Sign (v (R := R) i t) := by
  unfold v
  rw [ite_eq_right h]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem power_sign {x : Q} {i : C} (h : i ∈ mask x) : Sign (power (R := R) i x) := by
  obtain ⟨a,b,c,d⟩ := mem_mask.mp h
  exact (((v_sign a).mul (v_sign b)).mul (v_sign c)).mul (v_sign d)

theorem power_zero {x : Q} {i : C} (h : i ∉ mask x) : power (R := R) i x = 0 := by
  have hn : ¬(x.1 ≠ i ∧ x.2.1 ≠ i ∧ x.2.2.1 ≠ i ∧ x.2.2.2 ≠ i) :=
    fun hx => h (mem_mask.mpr hx)
  by_cases a : x.1 = i
  · simp [power, v, a]
  by_cases b : x.2.1 = i
  · simp [power, v, b]
  by_cases c : x.2.2.1 = i
  · simp [power, v, c]
  have d : x.2.2.2 = i := by_contra fun hd => hn ⟨a,b,c,hd⟩
  simp [power, v, d]

theorem power_const (i t : C) : power (R := R) i (t,t,t,t) = if t = i then 0 else 1 := by
  by_cases h : t = i
  · simp [power, v, h]
  · rcases v_sign (R := R) h with h' | h' <;> simp [power, h, h']

theorem coherent {x : Q} {i j : C} (hi : i ∈ mask x) (hj : j ∈ mask x) :
    power (R := R) i x = power j x := by
  by_cases h : i = j
  · rw [h]
  have same : ∀ a b u w : C, a ≠ b → u ≠ a → u ≠ b → w ≠ a → w ≠ b → u = w := by
    decide
  obtain ⟨a,b,c,d⟩ := x
  obtain ⟨ai,bi,ci,di⟩ := mem_mask.mp hi
  obtain ⟨aj,bj,cj,dj⟩ := mem_mask.mp hj
  have ba : b = a := same i j b a h bi bj ai aj
  have ca : c = a := same i j c a h ci cj ai aj
  have da : d = a := same i j d a h di dj ai aj
  subst b c d
  rw [power_const, power_const, ite_eq_right ai, ite_eq_right aj]

theorem local_sign (x : Q) : ∃ s : R, Sign s ∧
    ∀ i : C, power i x = if i ∈ mask x then s else 0 := by
  by_cases h : (mask x).Nonempty
  · obtain ⟨j,hj⟩ := h
    refine ⟨power j x, power_sign hj, ?_⟩
    intro i
    split
    · exact coherent (by assumption) hj
    · exact power_zero (by assumption)
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro i
    have hi : i ∉ mask x := fun hi => h ⟨i,hi⟩
    rw [ite_eq_right hi, power_zero hi]

theorem mask_probe (i : C) : mask (probe i) = {i} := by
  ext j
  rw [mem_mask, Finset.mem_singleton]
  fin_cases i <;> fin_cases j <;> decide

private theorem classify : ∀ S : Finset C, S.card ≤ 2 →
    S = ∅ ∨ (∃ i, S = {i}) ∨ (∃ i, S = Finset.univ.erase i) := by
  decide

/-- Every legal mask can be chosen with *positive* surviving entries. -/
theorem selector (S : Finset C) (h : S.card ≤ 2) :
    ∃ x : Q, mask x = S ∧ ∀ i : C, power (R := R) i x = if i ∈ S then 1 else 0 := by
  rcases classify S h with rfl | ⟨i,rfl⟩ | ⟨t,rfl⟩
  · refine ⟨(0,0,1,2), by decide, ?_⟩
    intro i
    rw [ite_eq_right (by simp : i ∉ (∅ : Finset C))]
    exact (power_good i).vanish _ (by unfold Rainbow; decide)
  · refine ⟨probe i, mask_probe i, ?_⟩
    intro j
    simp [isolate]
  · refine ⟨(t,t,t,t), ?_, ?_⟩
    · ext j
      simp [mem_mask, ne_comm]
    · intro i
      rw [power_const]
      by_cases ht : t = i
      · simp [ht]
      · simp [ht, Ne.symm ht]

variable {B L : Type*} [Fintype B]

/-- The entry of one label's full box. -/
def wordValue (w : B → C) (x : B → Q) : R := ∏ b, power (w b) (x b)

/-- A point fixes one common sign for all labels simultaneously. -/
theorem word_sign (x : B → Q) :
    ∃ s : R, Sign s ∧ ∀ w : B → C,
      wordValue w x = if ∀ b, w b ∈ mask (x b) then s else 0 := by
  choose r hr he using fun b => local_sign (R := R) (x b)
  refine ⟨∏ b, r b, ?_, ?_⟩
  · exact Finset.prod_induction r Sign (fun _ _ ha hb => ha.mul hb)
      (Or.inl rfl) (fun b _ => hr b)
  · intro w
    simp only [wordValue, he, Finset.prod_ite_zero, Finset.mem_univ, forall_true_left]

theorem word_nonzero {w : B → C} {x : B → Q} (h : wordValue (R := R) w x ≠ 0) :
    Sign (wordValue (R := R) w x) := by
  obtain ⟨s,hs,he⟩ := word_sign (R := R) x
  rw [he] at h ⊢
  split
  · exact hs
  · exact (h (ite_eq_right (by assumption))).elim

theorem word_selector (S : B → Finset C) (h : ∀ b, (S b).card ≤ 2) :
    ∃ x : B → Q, (∀ b, mask (x b) = S b) ∧ ∀ w : B → C,
      wordValue (R := R) w x = if ∀ b, w b ∈ S b then 1 else 0 := by
  choose x hx he using fun b => selector (R := R) (S b) (h b)
  refine ⟨x, hx, ?_⟩
  intro w
  simp only [wordValue, he, Finset.prod_ite_zero, Finset.mem_univ, forall_true_left,
    Finset.prod_const_one]

variable [Fintype L]

/-- The active labels under a blockwise mask. -/
def active (color : L → B → C) (S : B → Finset C) : Finset L :=
  Finset.univ.filter (fun l => ∀ b, color l b ∈ S b)

/-- The encoded tensor at a specified point. -/
def weighted (color : L → B → C) (weights : L → R) (x : B → Q) : R :=
  ∑ l, weights l * wordValue (color l) x

theorem weighted_sign (color : L → B → C) (x : B → Q) :
    ∃ s : R, Sign s ∧ ∀ weights : L → R,
      weighted color weights x =
        (∑ l ∈ active color (fun b => mask (x b)), weights l) * s := by
  obtain ⟨s,hs,he⟩ := word_sign (R := R) x
  refine ⟨s,hs,?_⟩
  intro weights
  simp only [weighted, he, active, Finset.sum_filter, Finset.sum_mul, mul_ite, ite_mul,
    mul_zero, zero_mul]

theorem weighted_selector (color : L → B → C) (S : B → Finset C)
    (h : ∀ b, (S b).card ≤ 2) :
    ∃ x : B → Q, (∀ b, mask (x b) = S b) ∧ ∀ weights : L → R,
      weighted color weights x = ∑ l ∈ active color S, weights l := by
  obtain ⟨x,hx,he⟩ := word_selector (R := R) S h
  refine ⟨x,hx,?_⟩
  intro weights
  simp only [weighted, he, active, Finset.sum_filter, mul_ite, mul_one, mul_zero]

/-- Distinct label words give an explicit sample equal to each weight. -/
theorem weighted_probe (color : L → B → C) (hc : Function.Injective color)
    (weights : L → R) (j : L) :
    weighted color weights (fun b => probe (color j b)) = weights j := by
  unfold weighted
  rw [Finset.sum_eq_single j]
  · simp [wordValue, isolate]
  · intro i _ hij
    have h : ¬ (∀ b, color i b = color j b) := fun e => hij (hc (funext e))
    simp [wordValue, isolate, Finset.prod_ite_zero, h]
  · simp

/-- Testing zero-set inclusion for two encoded tensors reduces exactly
to the zero equations on the legal masks, including cancellations. -/
theorem support_test (color : L → B → C) (u w : L → R) :
    (∀ x, weighted color u x = 0 → weighted color w x = 0) ↔
      ∀ S : B → Finset C, (∀ b, (S b).card ≤ 2) →
        (∑ l ∈ active color S, u l) = 0 → (∑ l ∈ active color S, w l) = 0 := by
  constructor
  · intro h S hS
    obtain ⟨x,_,he⟩ := weighted_selector (R := R) color S hS
    rw [← he, ← he]
    exact h x
  · intro h x
    obtain ⟨s,hs,he⟩ := weighted_sign (R := R) color x
    have ht := h (fun b => mask (x b)) (fun b => mask_size (x b))
    rw [he, he]
    rcases hs with rfl | rfl <;> simpa using ht

/-- Any property invariant under negation, such as membership in a
specified range of absolute values, is checked exactly by mask sums. -/
theorem range_test (color : L → B → C) (w : L → R)
    (P : R → Prop) (hn : ∀ a, P a → P (-a)) :
    (∀ x, P (weighted color w x)) ↔
      ∀ S : B → Finset C, (∀ b, (S b).card ≤ 2) →
        P (∑ l ∈ active color S, w l) := by
  constructor
  · intro h S hS
    obtain ⟨x,_,he⟩ := weighted_selector (R := R) color S hS
    rw [← he]
    exact h x
  · intro h x
    obtain ⟨s,hs,he⟩ := weighted_sign (R := R) color x
    have ht := h (fun b => mask (x b)) (fun b => mask_size (x b))
    rw [he]
    rcases hs with rfl | rfl
    · simpa using ht
    · simpa using hn _ ht

#print axioms mem_mask
#print axioms mask_size
#print axioms Sign.mul
#print axioms power_sign
#print axioms power_zero
#print axioms power_const
#print axioms coherent
#print axioms local_sign
#print axioms mask_probe
#print axioms selector
#print axioms word_sign
#print axioms word_nonzero
#print axioms word_selector
#print axioms weighted_sign
#print axioms weighted_selector
#print axioms weighted_probe
#print axioms support_test
#print axioms range_test
end LRBox
