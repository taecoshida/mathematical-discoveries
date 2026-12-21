import D14RingLinear
import D14SmithFinal
import D14Copies
import D14Markov
import D14Coeff

namespace GQ
set_option synthInstance.maxSize 1024
variable {q R V : ℕ}

/-- A single fixed integer mask, independent of coefficient group, with
explicit read points and complete linear/group-valued inverse. -/
theorem universal_group_D14 (hq : 4 ≤ q)
    (row : Fin R → Fin q → Option (Fin V × Bool)) :
    ∃ (M : Grid q (Fin (UDim q R V)) → ℤ)
      (read : Fin V → Grid q (Fin (UDim q R V))),
      (∀ (S : Type) [CommRing S], Nonempty (RowSubmodule row S ≃ₗ[S] MaskSubmodule M S)) ∧
      (∀ (G : Type) [AddCommGroup G],
        (∀ y : Fin V → G, RowLaws row y ↔
          ∃ g : Grid q (Fin (UDim q R V)) → G, (Lines g ∧ Q4.Supported M g) ∧ g ∘ read = y) ∧
        ∀ g f : Grid q (Fin (UDim q R V)) → G,
          (Lines g ∧ Q4.Supported M g) → (Lines f ∧ Q4.Supported M f) →
          g ∘ read = f ∘ read → g = f) ∧
      Nonempty (Pres.Presented (Pres.rowRel row) ≃+ Pres.Presented (Pres.maskRel M)) := by
  let T := concreteRingTile hq
  refine ⟨uMask hq T.toFullTile row, uRead (R:=R) hq T.toFullTile, ?_, ?_, ?_⟩
  · intro S _
    exact ⟨uRingLinearEquiv hq T row S⟩
  · intro G _
    constructor
    · intro y
      constructor
      · intro hy
        exact ⟨uAddW hq T.toFullTile row y, uAdd_forward hq T.toFullTile row y hy,
          funext (uAdd_probe hq T.toFullTile row y)⟩
      · rintro ⟨g,⟨hl,hs⟩,rfl⟩
        exact (u_inverse_group hq T row g hl hs).1
    · rintro g f ⟨hl,hs⟩ ⟨hl',hs'⟩ he
      exact (u_inverse_group hq T row g hl hs).2.trans
        ((congrArg (uAddW hq T.toFullTile row) he).trans (u_inverse_group hq T row f hl' hs').2.symm)
  · obtain ⟨E,_⟩ := u_presentation hq T row
    exact ⟨E⟩

#print axioms universal_group_D14
end GQ
