import Main
import Flat
import AxisSample

namespace LRDiscovery
open AxisRank LRBox TernaryAssembly
open scoped Classical

/-- The general D1 theorem, in the ordinary ternary coordinates. No extra
hypotheses: the array is primitive, all axis sums vanish, every rational
competitor with smaller support is proportional, every integer competitor
is an integer multiple, and the min/max nonzero magnitudes are exact. -/
theorem ternary_axis_circuit (n : ℕ) :
    ∃ d : ℕ, d ≤ 8 * (n+3)^6 ∧
      ∃ f : (Fin d → Fin 3) → ℤ, FlatProfile n f := by
  obtain ⟨color,hi,hr,ha,hs⟩ := small_family n separate_triple
  refine ⟨Fintype.card (SmallBlock n)*4, ?_, ?_⟩
  · simpa [Nat.mul_comm] using block_count_bound n
  · exact fin_profile n color hi hr (active_overlap color ha hs)

/-- Unconditional feasibility of the entire demand universe. -/
theorem all_demands_feasible (n : ℕ) (d : Demand n) :
    ∃ c, Allowed c ∧ meets d c :=
  feasible_meets separate_triple d

/-- D2 logarithmic compression, conditional only on a finite sampler's
uniform failure-frequency bound. Building the sampler and proving the
constant probability bound in Lean remain separate obligations. -/
theorem compressed_circuit {T : Type*} [Fintype T] (n : ℕ)
    (trial : T → Label n → Fin 3)
    (ha : ∀ t, Allowed (trial t)) (hT : 0 < Fintype.card T)
    (m : ℕ) (p : ℝ)
    (hbad : ∀ d : Demand n, (Fintype.card {t : T // ¬ meets d (trial t)} : ℝ) ≤
        (1-p) * (Fintype.card T : ℝ))
    (hm : Real.log (↑((n+3)^2 * ((n+3)^2+1)^2 : ℕ) : ℝ) < p * m) :
    ∃ f : (Fin (m*4) → Fin 3) → ℤ, FlatProfile n f := by
  obtain ⟨color,hi,hr,ha,hs⟩ := sample_family trial ha hT m p hbad hm
  let order : Fin m × Fin 4 ≃ Fin (m*4) := Fintype.equivFinOfCardEq (by simp)
  exact ⟨_, flat_profile order n color hi hr (active_overlap color ha hs)⟩

#print axioms ternary_axis_circuit
#print axioms all_demands_feasible
#print axioms compressed_circuit
end LRDiscovery
