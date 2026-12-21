import QAddressDim
import Mathlib.Data.Nat.Log

/-! Exact dimension padding for quaternary zero-line-sum circuits. -/
namespace Q4

variable {d : ℕ} {m H : ℤ} {R : Type*} [CommRing R]

/-- Tensor with the length-four column (1, -1, 0, 0). -/
def padAxis (f : (Fin d → Fin 4) → R) (x : Fin (d + 1) → Fin 4) : R :=
  ![(1 : R), -1, 0, 0] (x 0) * f (Fin.tail x)

theorem padAxis_cons (f : (Fin d → Fin 4) → R) (a : Fin 4) (x : Fin d → Fin 4) :
    padAxis f (Fin.cons a x) = ![(1 : R), -1, 0, 0] a * f x := by
  simp only [padAxis, Fin.cons_zero, Fin.tail_cons]

theorem padAxis_lines {f : (Fin d → Fin 4) → R} (h : Lines f) :
    Lines (padAxis f) := by
  intro i y
  obtain ⟨a,x,rfl⟩ : ∃ (a : Fin 4) (x : Fin d → Fin 4), Fin.cons a x = y :=
    ⟨y 0, Fin.tail y, Fin.cons_self_tail y⟩
  cases i using Fin.cases with
  | zero => simp [Fin.update_cons_zero, padAxis_cons]
  | succ j =>
    simp only [← Fin.cons_update, padAxis_cons, ← mul_add, h j x, mul_zero]

/-- The support constraint kills the last two slices, and the new line sum
determines the second from the first. The same proof works over ℚ and ℤ. -/
theorem padAxis_multiples {f : (Fin d → Fin 4) → R}
    (hm : ∀ g, Lines g → (∀ x, f x = 0 → g x = 0) →
      ∃ k : R, ∀ x, g x = k * f x)
    (g : (Fin (d+1) → Fin 4) → R) (hg : Lines g)
    (hs : ∀ x, padAxis f x = 0 → g x = 0) :
    ∃ k : R, ∀ x, g x = k * padAxis f x := by
  have hl : Lines (fun x : Fin d → Fin 4 => g (Fin.cons 0 x)) := by
    intro i x
    simpa only [← Fin.cons_update] using hg i.succ (Fin.cons 0 x)
  obtain ⟨k,hk⟩ := hm _ hl (by
    intro x hx
    apply hs
    simp [padAxis_cons, hx])
  refine ⟨k, fun y => ?_⟩
  obtain ⟨a,x,rfl⟩ : ∃ (a : Fin 4) (x : Fin d → Fin 4), Fin.cons a x = y :=
    ⟨y 0, Fin.tail y, Fin.cons_self_tail y⟩
  have h2 : g (Fin.cons 2 x) = 0 := hs _ (by simp [padAxis_cons])
  have h3 : g (Fin.cons 3 x) = 0 := hs _ (by simp [padAxis_cons])
  have h1 := hg 0 (Fin.cons 0 x)
  simp only [Fin.update_cons_zero, h2, h3, add_zero] at h1
  have hneg := eq_neg_of_add_eq_zero_right h1
  fin_cases a <;> simp [padAxis_cons, hneg, h2, h3, hk]

theorem padAxis_circuit {f : (Fin d → Fin 4) → ℚ} (h : Circuit f) :
    Circuit (padAxis f) := by
  refine ⟨padAxis_lines h.1, ?_, padAxis_multiples h.2.2⟩
  intro he
  apply h.2.1
  funext x
  simpa [padAxis_cons] using congrFun he (Fin.cons 0 x)

theorem padAxis_profile {f : (Fin d → Fin 4) → ℤ} (h : Profile m H f) :
    Profile m H (padAxis f) := by
  obtain ⟨hl,hc,hp,⟨a,ha⟩,⟨b,hb⟩,hs⟩ := h
  refine ⟨padAxis_lines hl, ?_, ?_, ?_, ?_, ?_⟩
  · have he : (fun x => (↑(padAxis f x) : ℚ)) = padAxis (fun x => (f x : ℚ)) := by
      funext y
      obtain ⟨t,x,rfl⟩ : ∃ (t : Fin 4) (x : Fin d → Fin 4), Fin.cons t x = y :=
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
    obtain ⟨t,x,rfl⟩ : ∃ (t : Fin 4) (x : Fin d → Fin 4), Fin.cons t x = y :=
      ⟨y 0, Fin.tail y, Fin.cons_self_tail y⟩
    fin_cases t <;> simp [padAxis_cons, hs x]

/-- No dimension congruence restriction is needed. -/
theorem pad_profile {f : (Fin d → Fin 4) → ℤ} (hf : Profile m H f)
    {D : ℕ} (hd : d ≤ D) : ∃ g : (Fin D → Fin 4) → ℤ, Profile m H g := by
  induction D, hd using Nat.le_induction with
  | base => exact ⟨f,hf⟩
  | succ _ _ ih =>
    obtain ⟨g,hg⟩ := ih
    exact ⟨padAxis g,padAxis_profile hg⟩

theorem growth_from_realization
    (hr : ∀ n : ℕ, ∃ f : Grid (Fin (11 + Nat.clog 2 (n+1) + Nat.clog 2 (n+2))) → ℤ,
      Profile (2^n) (2^(n+1)) f)
    (D : ℕ) (hd : 12 ≤ D) :
    ∃ f : Grid (Fin D) → ℤ,
      Profile (2^(2^((D-12)/2)-1 : ℕ)) (2^(2^((D-12)/2) : ℕ)) f := by
  let k := (D-12)/2
  have hk : 1 ≤ (2 : ℕ)^k := Nat.one_le_pow _ _ (by decide)
  have he : 2^k-1+1 = (2 : ℕ)^k := by omega
  have he' : 2^k-1+2 = (2 : ℕ)^k+1 := by omega
  have h := hr (2^k-1)
  rw [he, he', power_dimension] at h
  obtain ⟨g,hg⟩ := h
  exact pad_profile hg (by dsimp [k]; omega)

#print axioms pad_profile
#print axioms growth_from_realization
end Q4
