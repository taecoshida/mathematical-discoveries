import AxisSmall
import AxisTriples
import AxisOverlap
import Ambient

namespace LRDiscovery
open AxisRank LRBox TernaryAssembly

/-- End-to-end existence in a finite block layout, with no combinatorial
or support-minimality hypothesis. The number of scalar axes is four times
the number of blocks. -/
theorem primitive_circuit_blocks (n : ℕ) :
    ∃ f : (SmallBlock n → LRBox.Q) → ℤ, PrimitiveProfile n f := by
  obtain ⟨color,hi,hr,ha,hs⟩ := small_family n separate_triple
  exact ⟨_, ambient_profile n color hi hr (active_overlap color ha hs)⟩

/-- Every individual compression demand is feasible. -/
theorem block_count_bound (n : ℕ) :
    4 * Fintype.card (SmallBlock n) ≤ 8 * (n+3)^6 := by
  have h := small_count n
  omega

#print axioms primitive_circuit_blocks
#print axioms block_count_bound
end LRDiscovery
