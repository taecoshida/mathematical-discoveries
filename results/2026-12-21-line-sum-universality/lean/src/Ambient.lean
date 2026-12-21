import Bridge
import CircuitCriterion

/-! The entire ambient line kernel, with no restriction on the competitor's form.
The recursive block decomposition is transported through an equivalence. -/
namespace TernaryAssembly
open scoped BigOperators
variable {B L R : Type*} [CommRing R]

/-- A block section varies one quadruple and leaves every other block fixed. -/
def AmbientLines (f : (B → Q) → R) : Prop :=
  ∀ (b : B) (z : Q → B → Q), (∀ q, z q b = q) →
    (∀ q r j, j ≠ b → z q j = z r j) → LRBox.Lines (fun q => f (z q))

theorem ambient_iff_update [DecidableEq B] (f : (B → Q) → R) :
    AmbientLines f ↔ ∀ b x, LRBox.Lines (fun q => f (Function.update x b q)) := by
  constructor
  · intro h b x
    apply h b
    · intro q
      exact Function.update_self b q x
    · intro q r j hj
      rw [Function.update_of_ne hj, Function.update_of_ne hj]
  · intro h b z hb hz
    have he : (fun q => f (z q)) = fun q => f (Function.update (z (0,0,0,0)) b q) := by
      funext q
      congr 1
      funext j
      by_cases hj : j = b
      · subst j
        rw [hb, Function.update_self]
      · rw [Function.update_of_ne hj]
        exact hz _ _ _ hj
    rw [he]
    exact h b _

theorem weighted_lines [Fintype B] [Fintype L] (color : L → B → C) (u : L → R) :
    AmbientLines (LRBox.weighted color u) := by
  classical
  intro b z hb hz
  let coeff := fun l => u l * ∏ j ∈ Finset.univ.erase b,
      LRBox.power (color l j) (z (0,0,0,0) j)
  have he : (fun q => LRBox.weighted color u (z q)) =
      fun q => ∑ l, coeff l * LRBox.power (color l b) q := by
    funext q
    apply Finset.sum_congr rfl
    intro l _
    unfold coeff LRBox.wordValue
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ b), hb, mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro j hj
    rw [hz q (0,0,0,0) j (Finset.mem_erase.mp hj).1]
  rw [he]
  exact (LRBox.Good.sum Finset.univ (f := fun l q => coeff l * LRBox.power (color l b) q)
    (fun l => (LRBox.power_good _).smul _)).toLines

/-- The coordinate order of a recursive word, including the empty word. -/
def tuple (A : Type) : (m : ℕ) → Word A m ≃ (Fin m → A)
  | 0 => { toFun := fun _ => Fin.elim0
           invFun := fun _ => PUnit.unit
           left_inv := by intro x; cases x; rfl
           right_inv := by intro x; funext i; exact Fin.elim0 i }
  | m+1 => ((Equiv.refl A).prodCongr (tuple A m)).trans
      (Fin.consEquiv (fun _ : Fin (m+1) => A))

theorem tuple_select (m : ℕ) (w : W m) (i : Fin m) :
    tuple Q m (select s m w) i = s (tuple C m w i) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rcases w with ⟨a,t⟩
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih t j

theorem tuple_product (m : ℕ) (w : W m) (x : X m) :
    prodBox φ m w x = LRBox.wordValue (tuple C m w) (tuple Q m x) := by
  induction m with
  | zero => simp [prodBox, LRBox.wordValue]
  | succ m ih =>
    rcases w with ⟨i,w⟩
    rcases x with ⟨a,x⟩
    rw [LRBox.wordValue, Fin.prod_univ_succ]
    change φ i a * prodBox φ m w x = φ i a * LRBox.wordValue (tuple C m w) (tuple Q m x)
    rw [ih]

theorem tuple_lines (m : ℕ) (f : (Fin m → Q) → ℚ) (hf : AmbientLines f) :
    AllLines m (fun x => f (tuple Q m x)) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    constructor
    · intro x
      apply hf 0 (fun q => tuple Q (m+1) (q,x))
      · intro q; rfl
      · intro q r j hj
        cases j using Fin.cases with
        | zero => exact (hj rfl).elim
        | succ j => rfl
    · intro a
      apply ih (fun y => f (Fin.cons (α := fun _ => Q) a y))
      intro b z hb hz
      apply hf b.succ (fun q => Fin.cons (α := fun _ => Q) a (z q))
      · exact hb
      · intro q r j hj
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact hz q r j (fun he => hj (congrArg Fin.succ he))

section Layout
variable {m : ℕ} (e : B ≃ Fin m)

/-- An arbitrary ordering of the finite block type. -/
def layout (A : Type) : Word A m ≃ (B → A) :=
  (tuple A m).trans (e.symm.arrowCongr (Equiv.refl A))

theorem layout_select (w : W m) :
    layout e Q (select s m w) = fun b => LRBox.probe (layout e C w b) := by
  funext b
  exact tuple_select m w (e b)

theorem layout_product [Fintype B] (w : W m) (x : X m) :
    prodBox φ m w x = LRBox.wordValue (layout e C w) (layout e Q x) := by
  rw [tuple_product]
  symm
  exact Fintype.prod_equiv e _ _ (fun _ => rfl)

theorem layout_lines (f : (B → Q) → ℚ) (hf : AmbientLines f) :
    AllLines m (fun x => f (layout e Q x)) := by
  apply tuple_lines m (fun y => f (fun b => y (e b)))
  intro i z hi hz
  apply hf (e.symm i) (fun q b => z q (e b))
  · intro q; rw [e.apply_symm_apply, hi]
  · intro q r j hj
    exact hz q r _ (fun h => hj (e.eq_symm_apply.mpr h))

end Layout

section Span
variable [Fintype B] [Fintype L]

/-- Two full line-kernel tensors on the same union of boxes agree if their
isolated samples agree. No matrix rank or cancellation assumptions are used. -/
theorem ambient_ext (color : L → B → C) (f g : (B → Q) → ℚ)
    (hf : AmbientLines f) (hg : AmbientLines g)
    (mf : ∀ x, (∀ l, LRBox.wordValue (R := ℚ) (color l) x = 0) → f x = 0)
    (mg : ∀ x, (∀ l, LRBox.wordValue (R := ℚ) (color l) x = 0) → g x = 0)
    (hp : ∀ l, f (fun b => LRBox.probe (color l b)) =
      g (fun b => LRBox.probe (color l b))) : f = g := by
  let m := Fintype.card B
  let e : B ≃ Fin m := Fintype.equivFin B
  let M : Set (W m) := {w | ∃ l, layout e C w = color l}
  have transport (h : (B → Q) → ℚ)
      (hm : ∀ x, (∀ l, LRBox.wordValue (R := ℚ) (color l) x = 0) → h x = 0) :
      ∀ x, (∀ w ∈ M, prodBox φ m w x = 0) → h (layout e Q x) = 0 := by
    intro x hx
    apply hm
    intro l
    have hmem : (layout e C).symm (color l) ∈ M :=
      ⟨l, (layout e C).apply_symm_apply _⟩
    have he := hx _ hmem
    rw [layout_product e, Equiv.apply_symm_apply] at he
    exact he
  have hmf := transport f mf
  have hmg := transport g mg
  have heq : (fun w => f (layout e Q (select s m w))) =
      fun w => g (layout e Q (select s m w)) := by
    funext w
    by_cases hw : w ∈ M
    · obtain ⟨l,hl⟩ := hw
      rw [layout_select, hl]
      exact hp l
    · have hδ : ∀ i j, φ i (s j) = if i=j then 1 else 0 := LRBox.isolate
      exact (missing_word_zero φ s hδ m M _ hmf w hw).trans
        (missing_word_zero φ s hδ m M _ hmg w hw).symm
  have gf := good_of_mask m _ M (layout_lines e f hf) hmf
  have gg := good_of_mask m _ M (layout_lines e g hg) hmg
  funext x
  obtain ⟨y,rfl⟩ := (layout e Q).surjective x
  exact (concrete_expand m _ gf y).trans
    ((congrArg (fun t => synth φ m t y) heq).trans (concrete_expand m _ gg y).symm)

theorem weighted_mask (color : L → B → C) (z : L → R) (x : B → Q)
    (hx : ∀ l, LRBox.wordValue (R := R) (color l) x = 0) :
    LRBox.weighted color z x = 0 := by
  simp [LRBox.weighted, hx]

/-- No hidden ambient directions. The coefficients are the tensor's own samples. -/
theorem ambient_span (color : L → B → C) (hi : Function.Injective color)
    (g : (B → Q) → ℚ) (hg : AmbientLines g)
    (hm : ∀ x, (∀ l, LRBox.wordValue (R := ℚ) (color l) x = 0) → g x = 0) :
    g = LRBox.weighted color (fun l => g (fun b => LRBox.probe (color l b))) := by
  apply ambient_ext color _ _ hg (weighted_lines _ _) hm (weighted_mask _ _)
  intro l
  exact (LRBox.weighted_probe color hi (fun j => g (fun b => LRBox.probe (color j b))) l).symm

end Span

/-- Rational line-kernel membership, nonzero, and one-dimensional kernel
on the support. The competitor ranges over all ambient tensors. -/
def AmbientCircuit (f : (B → Q) → ℚ) : Prop :=
  AmbientLines f ∧ f ≠ 0 ∧ ∀ g : (B → Q) → ℚ, AmbientLines g →
    (∀ x, f x = 0 → g x = 0) → ∃ k : ℚ, ∀ x, g x = k * f x

theorem AmbientCircuit.minimal {f : (B → Q) → ℚ} (hf : AmbientCircuit f)
    (g : (B → Q) → ℚ) (hg : AmbientLines g) (hn : g ≠ 0)
    (hs : ∀ x, f x = 0 → g x = 0) : ∀ x, g x = 0 ↔ f x = 0 := by
  obtain ⟨k,hk⟩ := hf.2.2 g hg hs
  have hne : k ≠ 0 := by
    intro he
    apply hn
    funext x
    rw [hk, he, zero_mul, Pi.zero_apply]
  intro x
  rw [hk, mul_eq_zero, or_iff_right hne]

open AxisRank
variable [Fintype B]

theorem ambient_circuit (n : ℕ) (color : Label n → B → C)
    (hi : Function.Injective color) (hr : RealizesRows n color) :
    AmbientCircuit (LRBox.weighted color (weight n ℚ)) := by
  refine ⟨weighted_lines _ _, ?_, ?_⟩
  · intro he
    apply weight_ne_zero n ℚ
    funext l
    rw [← LRBox.weighted_probe color hi (weight n ℚ) l, he]
    rfl
  · intro g hg hs
    have hm := fun x hx => hs x (weighted_mask color (weight n ℚ) x hx)
    have he := ambient_span color hi g hg hm
    let z := fun l => g (fun b => LRBox.probe (color l b))
    have he' : g = LRBox.weighted color z := he
    rw [he'] at hs ⊢
    exact encoded_tensor_line n color hr z hs

theorem int_weighted_cast (n : ℕ) (color : Label n → B → C) :
    (fun x => (LRBox.weighted (R := ℤ) color (weight n ℤ) x : ℚ)) =
      LRBox.weighted color (weight n ℚ) := by
  have hw (l : Label n) : (weight n ℤ l : ℚ) = weight n ℚ l := by
    cases l <;> simp [weight, negWeight] <;> split <;> simp
  have hv (i t : C) : (LRBox.v (R := ℤ) i t : ℚ) = LRBox.v i t := by
    simp [LRBox.v, apply_ite (Int.cast : ℤ → ℚ)]
  funext x
  simp only [LRBox.weighted, LRBox.wordValue, LRBox.power, Int.cast_sum, Int.cast_mul,
    Int.cast_prod, hw, hv]

omit [Fintype B] in
theorem cast_lines {g : (B → Q) → ℤ} (hg : AmbientLines g) :
    AmbientLines (fun x => (g x : ℚ)) := by
  intro b z hb hz
  have h := hg b z hb hz
  constructor
  · intro i j k
    dsimp only
    exact_mod_cast h.A i j k
  · intro i j k
    dsimp only
    exact_mod_cast h.B i j k
  · intro i j k
    dsimp only
    exact_mod_cast h.C' i j k
  · intro i j k
    dsimp only
    exact_mod_cast h.D i j k

omit [Fintype B] in
/-- The difference of the p sample and the last pair sample, taken in
the order of AxisRank.gap, recovers the integral scalar. -/
theorem integer_multiple (f : (B → Q) → ℤ)
    (hf : AmbientCircuit (fun x => (f x : ℚ)))
    (a b : B → Q) (hd : f a - f b = 1)
    (g : (B → Q) → ℤ) (hg : AmbientLines g) (hs : ∀ x, f x = 0 → g x = 0) :
    ∀ x, g x = (g a - g b) * f x := by
  obtain ⟨k,hk⟩ := hf.2.2 _ (cast_lines hg)
    (fun x hx => Int.cast_eq_zero.mpr (hs x (Int.cast_eq_zero.mp hx)))
  have hk' : ((g a - g b : ℤ) : ℚ) = k := by
    rw [Int.cast_sub, hk, hk, ← mul_sub, ← Int.cast_sub, hd, Int.cast_one, mul_one]
  intro x
  apply (@Int.cast_inj ℚ _ _ _ _).mp
  rw [Int.cast_mul, hk', hk]

/-- A primitive integer circuit with specified sharp absolute-value bounds.
The rational circuit clause covers every ambient line-kernel competitor. -/
def PrimitiveProfile (n : ℕ) (f : (B → Q) → ℤ) : Prop :=
  AmbientLines f ∧ AmbientCircuit (fun x => (f x : ℚ)) ∧
  (∀ g : (B → Q) → ℤ, AmbientLines g → (∀ x, f x = 0 → g x = 0) →
    ∃ k : ℤ, ∀ x, g x = k * f x) ∧
  (∀ d : ℤ, (∀ i, d ∣ f i) → IsUnit d) ∧
  (∃ i, |f i| = 2^(n+1)) ∧ (∃ i, |f i| = 3 * 2^(n+1)) ∧
  (∀ i, f i = 0 ∨ ((2:ℤ)^(n+1) ≤ |f i| ∧ |f i| ≤ 3 * 2^(n+1)))

theorem ambient_profile (n : ℕ) (color : Label n → B → C)
    (hi : Function.Injective color) (hr : RealizesRows n color)
    (hOverlap : ∀ S : B → Finset C, (∀ b, (S b).card ≤ 2) →
      Overlap n (∑ l ∈ LRBox.active color S, weight n ℤ l)) :
    PrimitiveProfile n (LRBox.weighted color (weight n ℤ)) := by
  let f := LRBox.weighted color (weight n ℤ)
  have hc : AmbientCircuit (fun x => (f x : ℚ)) := by
    unfold f
    rw [int_weighted_cast]
    exact ambient_circuit n color hi hr
  refine ⟨weighted_lines _ _, hc, ?_, encoded_profile n color hi hOverlap⟩
  let sample := fun l b => LRBox.probe (color l b)
  let a := sample (Label.p false)
  let b := sample (Label.pair (Fin.last n) false)
  have hd : f a - f b = 1 := by
    unfold f a b sample
    rw [LRBox.weighted_probe color hi, LRBox.weighted_probe color hi]
    exact gap_weight n ℤ
  intro g hg hs
  exact ⟨_, integer_multiple f hc a b hd g hg hs⟩

#print axioms ambient_iff_update
#print axioms weighted_lines
#print axioms tuple_select
#print axioms tuple_product
#print axioms tuple_lines
#print axioms layout_select
#print axioms layout_product
#print axioms layout_lines
#print axioms ambient_ext
#print axioms weighted_mask
#print axioms ambient_span
#print axioms AmbientCircuit.minimal
#print axioms ambient_circuit
#print axioms int_weighted_cast
#print axioms cast_lines
#print axioms integer_multiple
#print axioms ambient_profile
end TernaryAssembly
