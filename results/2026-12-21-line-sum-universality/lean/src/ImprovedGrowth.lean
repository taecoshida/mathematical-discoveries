import Growth

namespace LRDiscovery
open AxisRank TernaryAssembly
open scoped Classical

/-- A demand-uniform probability floor sufficient to obtain the improved
dimension budget. The proof of this floor is supplied separately. -/
def SuccessFloor (K : ℕ) : Prop :=
  ∀ (n : ℕ) (d : Demand n),
    ((3:ℝ)^K)⁻¹ * (Fintype.card (Sampler.Tape n) : ℝ) ≤
      (Fintype.card {t : Sampler.Tape n // meets d (Sampler.sample t)} : ℝ)

theorem log_bound_of_success (K : ℕ) (hs : SuccessFloor K) :
    LogProfileBound (24*3^K) (32*3^K) := by
  intro n
  refine ⟨sampleLength K n * 4, ?_, ?_⟩
  · rw [Nat.mul_comm _ 4, sampleAxes]
  · apply compressed_circuit n Sampler.sample Sampler.sample_allowed Fintype.card_pos
      (sampleLength K n) ((3:ℝ)^K)⁻¹ _ (sampleLog K n)
    intro d
    let P : Sampler.Tape n → Prop := fun t => meets d (Sampler.sample t)
    have hle : Fintype.card {t // P t} ≤ Fintype.card (Sampler.Tape n) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    change (Fintype.card {t // ¬ P t} : ℝ) ≤ _
    rw [Fintype.card_subtype_compl P, Nat.cast_sub hle, sub_mul, one_mul]
    exact sub_le_sub_left (hs n d) _

theorem growth_of_success (K : ℕ) (hs : SuccessFloor K) (D : ℕ)
    (hD : 2*(24*3^K)+32*3^K ≤ D) :
    (∃ f : (Fin D → Fin 3) → ℤ,
      FlatProfile (2^((D-32*3^K)/(24*3^K)-2)) f) ∧
    (∀ f : (Fin D → Fin 3) → ℤ,
      FlatCircuit (fun x => (f x : ℚ)) →
      (∀ a : ℤ, (∀ i, a ∣ f i) → IsUnit a) →
      ∀ x, |f x| ≤ (2:ℤ)^(2^(2*D+1) : ℕ)) :=
  ⟨double_exponential_at_dimension (log_bound_of_success K hs) (by positivity) D hD,
    universal_double_exponential_upper D⟩

#print axioms log_bound_of_success
#print axioms growth_of_success
end LRDiscovery
