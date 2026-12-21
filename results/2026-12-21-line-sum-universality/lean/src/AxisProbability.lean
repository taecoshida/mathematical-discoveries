import Final

/-! Probability on a uniform finite tape. Recording the erased symbols as
well as the patched tape proves the lower bound without an independence
assumption on the output colors. -/
namespace LRDiscovery
open AxisRank TernaryAssembly
open scoped Classical

variable {I A : Type*} [Fintype I] [Fintype A]

/-- Overwrite the coordinates in `s` with the successful witness.
The resulting successful tape and the erased symbols recover the input. -/
theorem cylinder_count (P : (I → A) → Prop) (s : Finset I) (w : I → A)
    (hw : ∀ t, (∀ i ∈ s, t i = w i) → P t) :
    Fintype.card (I → A) ≤ Fintype.card A ^ s.card * Fintype.card {t // P t} := by
  let patch := fun (t : I → A) (i : I) => if i ∈ s then w i else t i
  have hp (t : I → A) : P (patch t) := hw _ (fun i hi => ite_eq_left hi)
  let save : (I → A) → (↥s → A) × {t // P t} :=
    fun t => (fun i => t i, ⟨patch t, hp t⟩)
  have hinj : Function.Injective save := by
    intro t u h
    funext i
    by_cases hi : i ∈ s
    · exact congrFun (congrArg Prod.fst h) ⟨i, hi⟩
    · have he : patch t i = patch u i :=
        congrFun (congrArg Subtype.val (congrArg Prod.snd h)) i
      simpa [patch, hi] using he
  have h := Fintype.card_le_of_injective save hinj
  rw [Fintype.card_prod, Fintype.card_fun (α := ↥s), Fintype.card_coe] at h
  exact h

variable [Nonempty A]

/-- A successful cylinder of width at most K guarantees a fraction
at least `|A|⁻ᴷ` of successful tapes. -/
theorem cylinder_success (P : (I → A) → Prop) (K : ℕ)
    (hc : ∃ (s : Finset I) (w : I → A), s.card ≤ K ∧
      ∀ t, (∀ i ∈ s, t i = w i) → P t) :
    ((Fintype.card A : ℝ)^K)⁻¹ * (Fintype.card (I → A) : ℝ) ≤
      (Fintype.card {t // P t} : ℝ) := by
  obtain ⟨s,w,hs,hw⟩ := hc
  have hA : 0 < (Fintype.card A : ℝ) := by exact_mod_cast (Fintype.card_pos (α := A))
  apply (inv_mul_le_iff₀ (pow_pos hA K)).mpr
  exact_mod_cast (cylinder_count P s w hw).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Fintype.card_pos hs))

/-- Complementary bound in the convention of `compressed_circuit`. -/
theorem cylinder_failure (P : (I → A) → Prop) (K : ℕ)
    (hc : ∃ (s : Finset I) (w : I → A), s.card ≤ K ∧
      ∀ t, (∀ i ∈ s, t i = w i) → P t) :
    (Fintype.card {t // ¬ P t} : ℝ) ≤
      (1 - ((Fintype.card A : ℝ)^K)⁻¹) * (Fintype.card (I → A) : ℝ) := by
  have hle : Fintype.card {t // P t} ≤ Fintype.card (I → A) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  rw [Fintype.card_subtype_compl P, Nat.cast_sub hle, sub_mul, one_mul]
  exact sub_le_sub_left (cylinder_success P K hc) _

/-- The local witness for each demand may use its own set of coordinates. -/
theorem cylinder_circuit (n : ℕ) (trial : (I → A) → Label n → Fin 3)
    (ha : ∀ t, Allowed (trial t)) (K : ℕ)
    (hc : ∀ d : Demand n, ∃ (s : Finset I) (w : I → A), s.card ≤ K ∧
      ∀ t : I → A, (∀ i ∈ s, t i = w i) → meets d (trial t))
    (m : ℕ)
    (hm : Real.log (↑((n+3)^2 * ((n+3)^2+1)^2 : ℕ) : ℝ) <
        ((Fintype.card A : ℝ)^K)⁻¹ * m) :
    ∃ f : (Fin (m*4) → Fin 3) → ℤ, FlatProfile n f :=
  compressed_circuit n trial ha Fintype.card_pos m ((Fintype.card A : ℝ)^K)⁻¹
    (fun d => cylinder_failure (fun t => meets d (trial t)) K (hc d)) hm

#print axioms cylinder_count
#print axioms cylinder_success
#print axioms cylinder_failure
#print axioms cylinder_circuit
end LRDiscovery
