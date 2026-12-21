import TripleDispatch
import TripleDarts
namespace AxisRank

/-- Every distinct unprescribed triple admits an allowed rainbow coloring,
uniformly in the number of levels. -/
theorem separate_triple {n : ℕ} (x y z : Label n) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hp : ¬Prescribed x y z) : ∃ c, Allowed c ∧ Rainbow c x y z :=
  Triples.dispatch Triples.ddd x y z hxy hxz hyz hp

#print axioms separate_triple
end AxisRank
