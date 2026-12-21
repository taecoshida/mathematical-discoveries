import D14MatrixUniversal
import Mathlib.Algebra.CharP.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace GQ.Profile
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

variable {q V : ℕ}

def diag (d : Fin V → ℕ) (i j : Fin V) : ℤ := if i = j then d i else 0

/-- One fixed set of probe cells, with a basis of free coordinates selected
by divisibility in each characteristic. -/
theorem diagonal (hq : 4 ≤ q) (d : Fin V → ℕ) :
    ∃ (D : ℕ) (M : Grid q (Fin D) → ℤ) (r : Fin V → Pres.Cell M),
      D ≤ UDim q (1 + V * (1 + V * (2 * Coeff.bits (diag d) + 2)))
          (1 + V + V * (V * (2 * Coeff.bits (diag d) + 2))) ∧
      Function.Injective r ∧ ∀ (K : Type) [Field K],
      ∃ e : MaskSubmodule M K ≃ₗ[K] ({i : Fin V // ringChar K ∣ d i} → K),
        ∀ g i, e g i = g.val (r i.val).val := by
  obtain ⟨D,M,r,hD,hr,h,_⟩ := matrix_universal_D14 hq (diag d)
  refine ⟨D,M,r,hD,hr,?_⟩
  intro K _
  let P := fun i => ringChar K ∣ d i
  let f : MaskSubmodule M K →ₗ[K] (Subtype P → K) :=
    { toFun := fun g i => g.val (r i.val).val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have eqn (x : Fin V → K) : (∀ i, ∑ j, diag d i j • x j = 0) ↔
      ∀ i, P i ∨ x i = 0 := by
    simp [diag,ite_smul,zsmul_eq_mul,mul_eq_zero,ringChar.spec,P]
  let y := fun (g : MaskSubmodule M K) (i : Fin V) => g.val (r i).val
  have law (g : MaskSubmodule M K) := (h K (y g)).2 g.val g.property.1 g.property.2 rfl
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have he : y a = y b := by
        funext i
        by_cases hi : P i
        · exact congrFun hab ⟨i,hi⟩
        · exact (((eqn _).mp (law a) i).resolve_left hi).trans
            (((eqn _).mp (law b) i).resolve_left hi).symm
      exact Subtype.ext (((h K (y a)).1.mp (law a)).unique
        ⟨a.property,rfl⟩ ⟨b.property,he.symm⟩)
    · intro z
      classical
      let x : Fin V → K := fun i => if hi : P i then z ⟨i,hi⟩ else 0
      have hx : ∀ i, P i ∨ x i = 0 := by
        intro i
        by_cases hi : P i <;> simp [x,hi]
      obtain ⟨g,⟨hg,hrg⟩,_⟩ := (h K x).1.mp ((eqn x).mpr hx)
      refine ⟨⟨g,hg⟩,?_⟩
      funext i
      exact (congrFun hrg i.val).trans (dite_eq_left i.property)
  exact ⟨LinearEquiv.ofBijective f hf,fun _ _ => rfl⟩

#print axioms diagonal
end GQ.Profile
