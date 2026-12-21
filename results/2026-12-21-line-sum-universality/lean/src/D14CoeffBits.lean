import D14Coeff
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Lattice.Fold
namespace GQ.Coeff
variable {R V q : ℕ}
def bits (A : Fin R → Fin V → ℤ) : ℕ :=
  Finset.univ.sup fun i => Finset.univ.sup fun j => Nat.clog 2 ((A i j).natAbs+1)

theorem bits_spec (A : Fin R → Fin V → ℤ) (b : ℕ) :
    bits A ≤ b ↔ ∀ i j, (A i j).natAbs < 2^b := by
  simp [bits, Finset.sup_le_iff, Nat.clog_le_iff_le_pow (by decide : 1 < 2), Nat.succ_le_iff]

theorem bits_bound (A : Fin R → Fin V → ℤ) :
    ∀ i j, (A i j).natAbs < 2^(bits A) := (bits_spec A _).mp le_rfl

/-- The width parameter is the least uniform binary precision of the matrix.
The same signed system works over all additive commutative groups. -/
theorem compile_all (A : Fin R → Fin V → ℤ) (hq : 3 ≤ q) :
    ∃ (r v : ℕ) (row : Fin r → Fin q → Option (Fin v × Bool)) (read : Fin V → Fin v),
      r ≤ 1 + R * (1 + V * (2 * bits A + 2)) ∧
      v ≤ 1 + V + R * (V * (2 * bits A + 2)) ∧
      (∀ i (j : Fin q), 3 ≤ j.val → row i j = none) ∧
      Function.Injective read ∧
      ∀ (S : Type) [AddCommGroup S] (x : Fin V → S),
        ((∀ i, ∑ j, A i j • x j = 0) ↔ ∃! z, RowLaws row z ∧ z ∘ read = x) ∧
        (∀ z, RowLaws row z → z ∘ read = x → ∀ i, ∑ j, A i j • x j = 0) := by
  obtain ⟨r,v,row,read,hr,hv,hs,hi,h⟩ := compile A hq _ (bits_bound A)
  refine ⟨r,v,row,read,hr,hv,hs,hi,fun S _ x => ?_⟩
  obtain ⟨he,hu⟩ := h S
  refine ⟨⟨fun hx => ?_,fun hz => (he x).mpr hz.exists⟩,
    fun z hz ez => (he x).mpr ⟨z,hz,ez⟩⟩
  obtain ⟨z,hz,ez⟩ := (he x).mp hx
  exact ⟨z,⟨hz,ez⟩,fun w hw => hu w z hw.1 hz (hw.2.trans ez.symm)⟩

#print axioms compile_all
end GQ.Coeff
