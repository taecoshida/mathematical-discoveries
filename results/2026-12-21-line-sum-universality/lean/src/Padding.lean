import Final
import Mathlib.Data.Nat.Log

/-! Exact dimension padding for ternary zero-line-sum circuits. -/
namespace LRDiscovery
open TernaryAssembly

variable {d n : ℕ} {R : Type*} [CommRing R]

/-- Tensor with the length-three column (1, -1, 0). -/
def padAxis (f : (Fin d → Fin 3) → R) (x : Fin (d + 1) → Fin 3) : R :=
  ![(1 : R), -1, 0] (x 0) * f (Fin.tail x)

theorem padAxis_cons (f : (Fin d → Fin 3) → R) (a : Fin 3) (x : Fin d → Fin 3) :
    padAxis f (Fin.cons a x) = ![(1 : R), -1, 0] a * f x := by
  simp only [padAxis, Fin.cons_zero, Fin.tail_cons]

theorem padAxis_lines {f : (Fin d → Fin 3) → R} (h : FlatLines f) :
    FlatLines (padAxis f) := by
  intro i y
  obtain ⟨a,x,rfl⟩ : ∃ (a : Fin 3) (x : Fin d → Fin 3), Fin.cons a x = y :=
    ⟨y 0, Fin.tail y, Fin.cons_self_tail y⟩
  cases i using Fin.cases with
  | zero => simp [Fin.update_cons_zero, padAxis_cons]
  | succ j =>
    simp only [← Fin.cons_update, padAxis_cons, ← mul_add, h j x, mul_zero]

/-- The support constraint kills the third slice, and the new line sum
determines the second from the first. The same proof works over ℚ and ℤ. -/
theorem padAxis_multiples {f : (Fin d → Fin 3) → R}
    (hm : ∀ g, FlatLines g → (∀ x, f x = 0 → g x = 0) →
      ∃ k : R, ∀ x, g x = k * f x)
    (g : (Fin (d+1) → Fin 3) → R) (hg : FlatLines g)
    (hs : ∀ x, padAxis f x = 0 → g x = 0) :
    ∃ k : R, ∀ x, g x = k * padAxis f x := by
  have hl : FlatLines (fun x : Fin d → Fin 3 => g (Fin.cons 0 x)) := by
    intro i x
    simpa only [← Fin.cons_update] using hg i.succ (Fin.cons 0 x)
  obtain ⟨k,hk⟩ := hm _ hl (by
    intro x hx
    apply hs
    simp [padAxis_cons, hx])
  refine ⟨k, fun y => ?_⟩
  obtain ⟨a,x,rfl⟩ : ∃ (a : Fin 3) (x : Fin d → Fin 3), Fin.cons a x = y :=
    ⟨y 0, Fin.tail y, Fin.cons_self_tail y⟩
  have h2 : g (Fin.cons 2 x) = 0 := hs _ (by simp [padAxis_cons])
  have h1 := hg 0 (Fin.cons 0 x)
  simp only [Fin.update_cons_zero, h2, add_zero] at h1
  have hneg := eq_neg_of_add_eq_zero_right h1
  fin_cases a <;> simp [padAxis_cons, hneg, h2, hk]

theorem padAxis_circuit {f : (Fin d → Fin 3) → ℚ} (h : FlatCircuit f) :
    FlatCircuit (padAxis f) := by
  refine ⟨padAxis_lines h.1, ?_, padAxis_multiples h.2.2⟩
  intro he
  apply h.2.1
  funext x
  simpa [padAxis_cons] using congrFun he (Fin.cons 0 x)

theorem padAxis_profile {f : (Fin d → Fin 3) → ℤ} (h : FlatProfile n f) :
    FlatProfile n (padAxis f) := by
  obtain ⟨hl,hc,hm,hp,⟨a,ha⟩,⟨b,hb⟩,hs⟩ := h
  refine ⟨padAxis_lines hl, ?_, padAxis_multiples hm, ?_, ?_, ?_, ?_⟩
  · have he : (fun x => (↑(padAxis f x) : ℚ)) = padAxis (fun x => (f x : ℚ)) := by
      funext y
      obtain ⟨t,x,rfl⟩ : ∃ (t : Fin 3) (x : Fin d → Fin 3), Fin.cons t x = y :=
        ⟨y 0, Fin.tail y, Fin.cons_self_tail y⟩
      fin_cases t <;> simp [padAxis_cons]
    rw [he]
    exact padAxis_circuit hc
  · intro r hr
    apply hp r
    intro x
    simpa [padAxis_cons] using hr (Fin.cons 0 x)
  · exact ⟨Fin.cons 0 a, by simpa [padAxis_cons] using ha⟩
  · exact ⟨Fin.cons 0 b, by simpa [padAxis_cons] using hb⟩
  · intro y
    obtain ⟨t,x,rfl⟩ : ∃ (t : Fin 3) (x : Fin d → Fin 3), Fin.cons t x = y :=
      ⟨y 0, Fin.tail y, Fin.cons_self_tail y⟩
    fin_cases t <;> simp [padAxis_cons, hs x]

/-- No dimension congruence restriction is needed. -/
theorem pad_profile {f : (Fin d → Fin 3) → ℤ} (hf : FlatProfile n f)
    {D : ℕ} (hd : d ≤ D) : ∃ g : (Fin D → Fin 3) → ℤ, FlatProfile n g := by
  induction D, hd using Nat.le_induction with
  | base => exact ⟨f,hf⟩
  | succ _ _ ih =>
    obtain ⟨g,hg⟩ := ih
    exact ⟨padAxis g,padAxis_profile hg⟩

theorem fixed_dimension_circuit (n D : ℕ) (h : 8 * (n+3)^6 ≤ D) :
    ∃ f : (Fin D → Fin 3) → ℤ, FlatProfile n f := by
  obtain ⟨d,hd,f,hf⟩ := ternary_axis_circuit n
  exact pad_profile hf (hd.trans h)

/-- An integer formulation of the compressed dimension estimate. -/
def LogProfileBound (A B : ℕ) : Prop :=
  ∀ n : ℕ, ∃ d : ℕ, d ≤ A * Nat.log2 (n+3) + B ∧
    ∃ f : (Fin d → Fin 3) → ℤ, FlatProfile n f

theorem log2_pow_add_three (k : ℕ) : Nat.log2 (2^k + 3) ≤ k + 2 := by
  have h : 1 ≤ (2 : ℕ)^k := Nat.one_le_pow _ _ (by decide)
  have he : 2^k + 3 ≤ (2 : ℕ)^(k+2) := by
    rw [pow_add]
    omega
  rw [Nat.log2_eq_log_two]
  exact (Nat.log_mono_right he).trans_eq (Nat.log_pow (by decide) _)

/-- The profile forces minimum nonzero magnitude 2^(2^k + 1)
and maximum magnitude 3 times that, at every dimension above the threshold. -/
theorem double_exponential_profile {A B : ℕ} (hb : LogProfileBound A B)
    (k D : ℕ) (hd : A * (k+2) + B ≤ D) :
    ∃ f : (Fin D → Fin 3) → ℤ, FlatProfile (2^k) f := by
  obtain ⟨d,h,f,hf⟩ := hb (2^k)
  exact pad_profile hf (h.trans ((Nat.add_le_add_right
    (Nat.mul_le_mul_left A (log2_pow_add_three k)) B).trans hd))

theorem double_exponential_at_dimension {A B : ℕ} (hb : LogProfileBound A B)
    (hA : 0 < A) (D : ℕ) (hd : 2*A + B ≤ D) :
    ∃ f : (Fin D → Fin 3) → ℤ, FlatProfile (2^((D - B) / A - 2)) f := by
  have ht : 2 ≤ (D - B) / A := (Nat.le_div_iff_mul_le hA).mpr (by omega)
  apply double_exponential_profile hb
  rw [Nat.sub_add_cancel ht]
  have hm := Nat.mul_div_le (D - B) A
  omega

#print axioms padAxis_lines
#print axioms padAxis_multiples
#print axioms padAxis_circuit
#print axioms padAxis_profile
#print axioms pad_profile
#print axioms fixed_dimension_circuit
#print axioms log2_pow_add_three
#print axioms double_exponential_profile
#print axioms double_exponential_at_dimension
end LRDiscovery
