import SampleLength
import AxisProbability
import AxisSampler
import Padding

namespace LRDiscovery
open AxisRank TernaryAssembly
open scoped Classical

/-- Conservative local tape width (a constant independent of n). -/
def compressionK : ℕ := 21
def compressionA : ℕ := 24*3^compressionK
def compressionB : ℕ := 32*3^compressionK

theorem compressionA_pos : 0 < compressionA := by
  unfold compressionA; positivity

/-- Concrete probability lower bound for every demand. -/
theorem sampler_success (n : ℕ) (d : Demand n) :
    ((3:ℝ)^compressionK)⁻¹ * (Fintype.card (Sampler.Tape n) : ℝ) ≤
      (Fintype.card {t : Sampler.Tape n // meets d (Sampler.sample t)} : ℝ) := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat, compressionK] using cylinder_success (fun t : Sampler.Tape n => meets d (Sampler.sample t))
    21 (Sampler.cylinder21 d)

/-- D4: unconditional logarithmic-size primitive circuit. -/
theorem logarithmic_circuit (n : ℕ) :
    ∃ f : (Fin (sampleLength compressionK n * 4) → Fin 3) → ℤ, FlatProfile n f := by
  apply cylinder_circuit n Sampler.sample Sampler.sample_allowed compressionK
    (fun d => Sampler.cylinder21 d)
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using sampleLog compressionK n

theorem exact_log_bound : LogProfileBound compressionA compressionB := by
  intro n
  refine ⟨sampleLength compressionK n * 4, ?_, logarithmic_circuit n⟩
  rw [Nat.mul_comm _ 4, sampleAxes]
  exact le_rfl

/-- In every sufficiently large integer dimension D, a primitive circuit
with individual imbalance exactly three has maximum magnitude
3 · 2^(2^((D-B)/A-2)+1). -/
theorem double_exponential_lower (D : ℕ) (hD : 2*compressionA+compressionB ≤ D) :
    ∃ f : (Fin D → Fin 3) → ℤ,
      FlatProfile (2^((D-compressionB)/compressionA-2)) f :=
  double_exponential_at_dimension exact_log_bound compressionA_pos D hD

#print axioms sampler_success
#print axioms logarithmic_circuit
#print axioms exact_log_bound
#print axioms double_exponential_lower
end LRDiscovery
