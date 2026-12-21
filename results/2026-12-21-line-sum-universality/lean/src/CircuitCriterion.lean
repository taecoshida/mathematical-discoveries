import AxisRank
import BoxMasks
namespace TernaryAssembly
open scoped BigOperators
open AxisRank LRBox
variable {B : Type*} [Fintype B] (n : ℕ)
def RealizesRows (color : AxisRank.Label n → B → LRBox.C) : Prop :=
  ∀ row : AxisRank.Row n, ∃ S : B → Finset LRBox.C,
    (∀ b, (S b).card ≤ 2) ∧
    ∀ z : AxisRank.Label n → ℚ,
      AxisRank.sums z row = ∑ l ∈ LRBox.active color S, z l

theorem encoded_coeff_line (color : AxisRank.Label n → B → LRBox.C)
    (hr : RealizesRows n color)
    (z : AxisRank.Label n → ℚ)
    (hs : ∀ x, LRBox.weighted color (AxisRank.weight n ℚ) x = 0 →
      LRBox.weighted color z x = 0) :
    z = AxisRank.gap z • AxisRank.weight n ℚ := by
  apply AxisRank.solution_formula
  change AxisRank.sums z = 0
  funext row
  obtain ⟨S,hS,hR⟩ := hr row
  have hw := AxisRank.row_zero (AxisRank.weight_solves n ℚ) row
  have hw' : (∑ l ∈ LRBox.active color S, AxisRank.weight n ℚ l) = 0 := by
    rw [← hR]
    exact hw
  have hz := (LRBox.support_test color (AxisRank.weight n ℚ) z).mp hs S hS hw'
  rw [hR]
  exact hz

theorem encoded_tensor_line (color : AxisRank.Label n → B → LRBox.C)
    (hr : RealizesRows n color)
    (z : AxisRank.Label n → ℚ)
    (hs : ∀ x, LRBox.weighted color (AxisRank.weight n ℚ) x = 0 →
      LRBox.weighted color z x = 0) :
    ∃ k : ℚ, ∀ x, LRBox.weighted color z x =
      k * LRBox.weighted color (AxisRank.weight n ℚ) x := by
  refine ⟨AxisRank.gap z, ?_⟩
  intro x
  have he := encoded_coeff_line n color hr z hs
  -- use pointwise scaling rather than rewriting z on the right
  conv_lhs => rw [he]
  simp only [LRBox.weighted, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem encoded_profile (color : AxisRank.Label n → B → LRBox.C)
    (hi : Function.Injective color)
    (hOverlap : ∀ S : B → Finset LRBox.C, (∀ b, (S b).card ≤ 2) →
      AxisRank.Overlap n (∑ l ∈ LRBox.active color S, AxisRank.weight n ℤ l)) :
    let f := LRBox.weighted color (AxisRank.weight n ℤ)
    (∀ d : ℤ, (∀ i, d ∣ f i) → IsUnit d) ∧
    (∃ i, |f i| = 2^(n+1)) ∧ (∃ i, |f i| = 3 * 2^(n+1)) ∧
    (∀ i, f i = 0 ∨ ((2:ℤ)^(n+1) ≤ |f i| ∧ |f i| ≤ 3 * 2^(n+1))) := by
  apply AxisRank.profile
  · intro l
    exact ⟨fun b => LRBox.probe (color l b), Or.inl (LRBox.weighted_probe color hi _ l)⟩
  · intro x
    obtain ⟨s,hs,he⟩ := LRBox.weighted_sign (R := ℤ) color x
    refine ⟨_, hOverlap (fun b => LRBox.mask (x b)) (fun b => LRBox.mask_size (x b)), ?_⟩
    rcases hs with rfl | rfl <;> simp [he]

#print axioms encoded_coeff_line
#print axioms encoded_tensor_line
#print axioms encoded_profile
end TernaryAssembly
