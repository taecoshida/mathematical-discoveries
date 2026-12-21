import Ambient

/-! Ordinary ternary coordinate arrays indexed by an arbitrary ordering of
the four axes of each block. All line constraints are literal update sums. -/
namespace TernaryAssembly
variable {B I R : Type*} [CommRing R]

def quad : (Fin 4 → C) ≃ Q where
  toFun := fun x => (x 0, x 1, x 2, x 3)
  invFun := fun q => ![q.1,q.2.1,q.2.2.1,q.2.2.2]
  left_inv := by intro x; funext i; fin_cases i <;> rfl
  right_inv := by intro q; rfl

def flatEquiv (e : B × Fin 4 ≃ I) : (I → C) ≃ (B → Q) where
  toFun := fun x b => quad (fun i => x (e (b,i)))
  invFun := fun y i => quad.symm (y (e.symm i).1) (e.symm i).2
  left_inv := by
    intro x
    funext j
    obtain ⟨⟨b,i⟩,rfl⟩ := e.surjective j
    simp only [Equiv.symm_apply_apply]
  right_inv := by
    intro y
    funext b
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

def FlatLines [DecidableEq I] (f : (I → C) → R) : Prop :=
  ∀ (j : I) (x : I → C), f (Function.update x j 0) + f (Function.update x j 1) +
    f (Function.update x j 2) = 0

theorem quad_lines (g : Q → R) :
    FlatLines (fun y => g (quad y)) ↔ LRBox.Lines g := by
  constructor
  · intro h
    constructor
    · intro i j k
      exact h 0 ![0,i,j,k]
    · intro i j k
      exact h 1 ![i,0,j,k]
    · intro i j k
      exact h 2 ![i,j,0,k]
    · intro i j k
      exact h 3 ![i,j,k,0]
  · intro h j x
    fin_cases j
    · exact h.A (x 1) (x 2) (x 3)
    · exact h.B (x 0) (x 2) (x 3)
    · exact h.C' (x 0) (x 1) (x 3)
    · exact h.D (x 0) (x 1) (x 2)

variable [DecidableEq I] (e : B × Fin 4 ≃ I)

theorem flat_update [DecidableEq B] (x : I → C) (b : B) (i : Fin 4) (t : C) :
    flatEquiv e (Function.update x (e (b,i)) t) =
      Function.update (flatEquiv e x) b
        (quad (Function.update (quad.symm (flatEquiv e x b)) i t)) := by
  have hflat (z : I → C) (a : B) : flatEquiv e z a = quad (fun j => z (e (a,j))) := rfl
  have hq : quad.symm (flatEquiv e x b) = fun j => x (e (b,j)) :=
    quad.symm_apply_apply (fun j => x (e (b,j)))
  rw [hq]
  funext c
  by_cases hc : c = b
  · subst c
    rw [Function.update_self]
    rw [hflat]
    apply congrArg quad
    funext j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (show e (b,j) ≠ e (b,i) from
          fun h => hj (congrArg Prod.snd (e.injective h))), Function.update_of_ne hj]
  · rw [Function.update_of_ne hc]
    rw [hflat, hflat]
    apply congrArg quad
    funext j
    exact Function.update_of_ne (show e (c,j) ≠ e (b,i) from
      fun h => hc (congrArg Prod.fst (e.injective h))) _ _

theorem flat_lines (f : (B → Q) → R) :
    FlatLines (fun x => f (flatEquiv e x)) ↔ AmbientLines f := by
  classical
  rw [ambient_iff_update]
  constructor
  · intro h b x
    apply (quad_lines _).mp
    intro i y
    have hh := h (e (b,i)) ((flatEquiv e).symm (Function.update x b (quad y)))
    simpa only [flat_update, Equiv.apply_symm_apply, Function.update_self,
      Equiv.symm_apply_apply, Function.update_idem] using hh
  · intro h j x
    obtain ⟨⟨b,i⟩,rfl⟩ := e.surjective j
    have hh := (quad_lines _).mpr (h b (flatEquiv e x)) i (quad.symm (flatEquiv e x b))
    simpa only [flat_update] using hh

theorem flat_pullback (g : (I → C) → R) (hg : FlatLines g) :
    AmbientLines (fun y => g ((flatEquiv e).symm y)) := by
  apply (flat_lines e _).mp
  simpa only [Equiv.symm_apply_apply] using hg

/-- Kernel membership and one-dimensionality on the support, expressed
entirely in the usual ternary axis coordinates. -/
def FlatCircuit (f : (I → C) → ℚ) : Prop :=
  FlatLines f ∧ f ≠ 0 ∧ ∀ g : (I → C) → ℚ, FlatLines g →
    (∀ x, f x = 0 → g x = 0) → ∃ k : ℚ, ∀ x, g x = k * f x

theorem flat_circuit (f : (B → Q) → ℚ) (hf : AmbientCircuit f) :
    FlatCircuit (fun x => f (flatEquiv e x)) := by
  refine ⟨(flat_lines e f).mpr hf.1, ?_, ?_⟩
  · intro h
    apply hf.2.1
    funext y
    simpa only [Equiv.apply_symm_apply, Pi.zero_apply] using congrFun h ((flatEquiv e).symm y)
  · intro g hg hs
    obtain ⟨k,hk⟩ := hf.2.2 _ (flat_pullback e g hg)
      (by intro y hy; apply hs; simpa only [Equiv.apply_symm_apply] using hy)
    refine ⟨k, fun x => ?_⟩
    simpa only [Equiv.symm_apply_apply] using hk (flatEquiv e x)

theorem FlatCircuit.minimal {f : (I → C) → ℚ} (hf : FlatCircuit f)
    (g : (I → C) → ℚ) (hg : FlatLines g) (hn : g ≠ 0)
    (hs : ∀ x, f x = 0 → g x = 0) : ∀ x, g x = 0 ↔ f x = 0 := by
  obtain ⟨k,hk⟩ := hf.2.2 g hg hs
  have hne : k ≠ 0 := by
    intro he
    apply hn
    funext x
    rw [hk, he, zero_mul, Pi.zero_apply]
  intro x
  rw [hk, mul_eq_zero, or_iff_right hne]

def FlatProfile (n : ℕ) (f : (I → C) → ℤ) : Prop :=
  FlatLines f ∧ FlatCircuit (fun x => (f x : ℚ)) ∧
  (∀ g : (I → C) → ℤ, FlatLines g → (∀ x, f x = 0 → g x = 0) →
    ∃ k : ℤ, ∀ x, g x = k * f x) ∧
  (∀ d : ℤ, (∀ i, d ∣ f i) → IsUnit d) ∧
  (∃ i, |f i| = 2^(n+1)) ∧ (∃ i, |f i| = 3 * 2^(n+1)) ∧
  (∀ i, f i = 0 ∨ ((2:ℤ)^(n+1) ≤ |f i| ∧ |f i| ≤ 3 * 2^(n+1)))

theorem flatten_profile {n : ℕ} {f : (B → Q) → ℤ} (hf : PrimitiveProfile n f) :
    FlatProfile n (fun x => f (flatEquiv e x)) := by
  obtain ⟨hl,hc,hm,hp,⟨a,ha⟩,⟨b,hb⟩,hs⟩ := hf
  refine ⟨(flat_lines e f).mpr hl, flat_circuit e _ hc, ?_, ?_, ?_, ?_, fun x => hs _⟩
  · intro g hg hx
    obtain ⟨k,hk⟩ := hm _ (flat_pullback e g hg)
      (by intro y hy; apply hx; simpa only [Equiv.apply_symm_apply] using hy)
    refine ⟨k, fun x => ?_⟩
    simpa only [Equiv.symm_apply_apply] using hk (flatEquiv e x)
  · intro d hd
    apply hp d
    intro y
    simpa only [Equiv.apply_symm_apply] using hd ((flatEquiv e).symm y)
  · exact ⟨(flatEquiv e).symm a, by simpa only [Equiv.apply_symm_apply] using ha⟩
  · exact ⟨(flatEquiv e).symm b, by simpa only [Equiv.apply_symm_apply] using hb⟩

open AxisRank
variable [Fintype B]

theorem flat_profile (n : ℕ) (color : Label n → B → C)
    (hi : Function.Injective color) (hr : RealizesRows n color)
    (hOverlap : ∀ S : B → Finset C, (∀ b, (S b).card ≤ 2) →
      Overlap n (∑ l ∈ LRBox.active color S, weight n ℤ l)) :
    FlatProfile n (fun x => LRBox.weighted color (weight n ℤ) (flatEquiv e x)) :=
  flatten_profile e (ambient_profile n color hi hr hOverlap)

theorem fin_profile (n : ℕ) (color : Label n → B → C)
    (hi : Function.Injective color) (hr : RealizesRows n color)
    (hOverlap : ∀ S : B → Finset C, (∀ b, (S b).card ≤ 2) →
      Overlap n (∑ l ∈ LRBox.active color S, weight n ℤ l)) :
    ∃ f : (Fin (Fintype.card B * 4) → C) → ℤ, FlatProfile n f := by
  let order : B × Fin 4 ≃ Fin (Fintype.card B * 4) := Fintype.equivFinOfCardEq
    (by rw [Fintype.card_prod, Fintype.card_fin])
  exact ⟨_, flat_profile order n color hi hr hOverlap⟩

#print axioms quad_lines
#print axioms flat_update
#print axioms flat_lines
#print axioms flat_pullback
#print axioms flat_circuit
#print axioms FlatCircuit.minimal
#print axioms flatten_profile
#print axioms flat_profile
#print axioms fin_profile
end TernaryAssembly
