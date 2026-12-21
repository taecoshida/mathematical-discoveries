import Threshold
import Width11
import Symmetry
import ImprovedGrowth

namespace LRDiscovery
open AxisRank TernaryAssembly
open scoped Classical

/-- All demands, all levels: 6/3^11 successful fraction, at least 3^-10. -/
theorem sampler_success_D6_six (n : ℕ) (d : Demand n) :
    6 * ((3:ℝ)^11)⁻¹ * (Fintype.card (Sampler.Tape n) : ℝ) ≤
      (Fintype.card {t : Sampler.Tape n // meets d (Sampler.sample t)} : ℝ) :=
  Sampler.success_six d (Sampler.cylinder11 d)

theorem sampler_success_D6 : SuccessFloor 10 :=
  fun _ d => Sampler.success10 d (Sampler.cylinder11 d)

theorem exact_log_bound_D6 : LogProfileBound (24*3^10) (32*3^10) :=
  log_bound_of_success 10 sampler_success_D6

/-- D6: improved sufficient dimension, exact individual imbalance three. -/
theorem double_exponential_growth_D6 (D : ℕ)
    (hD : 2*(24*3^10)+32*3^10 ≤ D) :
    (∃ f : (Fin D → Fin 3) → ℤ,
      FlatProfile (2^((D-32*3^10)/(24*3^10)-2)) f) ∧
    (∀ f : (Fin D → Fin 3) → ℤ,
      FlatCircuit (fun x => (f x : ℚ)) →
      (∀ a : ℤ, (∀ i, a ∣ f i) → IsUnit a) →
      ∀ x, |f x| ≤ (2:ℤ)^(2^(2*D+1) : ℕ)) :=
  growth_of_success 10 sampler_success_D6 D hD

/-- Single combined threshold-and-growth statement. -/
theorem threshold_and_growth_D6 :
    (∀ (D : ℕ) (f : (Fin D → Fin 3) → ℤ),
      FlatCircuit (fun x => (f x : ℚ)) →
      (∀ a : ℤ, (∀ i, a ∣ f i) → IsUnit a) →
      (∀ x y, f y ≠ 0 → |f x| < 3 * |f y|) →
      ∀ x, |f x| ≤ 2) ∧
    (∀ D : ℕ, 2*(24*3^10)+32*3^10 ≤ D →
      ∃ f : (Fin D → Fin 3) → ℤ,
        FlatProfile (2^((D-32*3^10)/(24*3^10)-2)) f) :=
  ⟨fun _ _ hc hp hr x => hc.height_le_two hp hr x,
    fun D hD => (double_exponential_growth_D6 D hD).1⟩

#print axioms sampler_success_D6_six
#print axioms sampler_success_D6
#print axioms exact_log_bound_D6
#print axioms double_exponential_growth_D6
#print axioms threshold_and_growth_D6
end LRDiscovery
