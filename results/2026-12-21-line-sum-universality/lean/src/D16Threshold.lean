import D16RowsFinal
import D16Obstruction
import D16Odd

namespace GQ
open Pres
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

theorem ternary_rows_universal : RowsUniversal 3 :=
  fun _ _ row => SignedRows.universal row

theorem ternary_matrix_universal : MatrixUniversal 3 :=
  rows_to_matrix ternary_rows_universal

/-- A sharp threshold, with the abstract universal realization property
including unique lifts over every additive commutative group. -/
theorem alphabet_threshold {q : ℕ} (hq : 2 ≤ q) :
    MatrixUniversal q ↔ 3 ≤ q := by
  constructor
  · intro h
    by_contra hn
    have hq' : q = 2 := by omega
    subst q
    exact binary_not_universal h
  · intro h
    by_cases he : q = 3
    · subst q
      exact ternary_matrix_universal
    · exact matrix_universal_ge_four (by omega)

theorem fg_iff_incidence_D16 {q : ℕ} (hq : 3 ≤ q) (G : Type*) [AddCommGroup G] :
    IsAddFG G ↔ ∃ (D : ℕ) (M : Grid q (Fin D) → ℤ),
      Nonempty (G ≃+ TransposeCoker (incidence M)) :=
  fg_iff_of_matrix ((alphabet_threshold (by omega)).mpr hq) G

theorem universal_fg_threshold {q : ℕ} (hq : 2 ≤ q) :
    (∀ (G : Type) [AddCommGroup G] [IsAddFG G],
      ∃ (D : ℕ) (M : Grid q (Fin D) → ℤ),
        Nonempty (G ≃+ TransposeCoker (incidence M))) ↔ 3 ≤ q := by
  constructor
  · intro h
    by_contra hn
    have he : q = 2 := by omega
    subst q
    have hf : IsAddFG (ZMod 2) := Module.Finite.iff_addGroup_fg.mp Module.Finite.of_finite
    exact binary_no_ZMod2 (h (ZMod 2))
  · intro h G _ hf
    exact (fg_iff_incidence_D16 h G).mp hf

theorem ternary_sparse_dimension {R V : ℕ} (a : Fin R → Fin V → ℤ) :
    ∃ (D : ℕ) (M : Grid 3 (Fin D) → ℤ) (p : Fin V → Pres.Cell M),
      D ≤ Nat.clog 2 (1 + V + Coeff.matrixCost a) +
          2 * Nat.clog 2 (1 + R + Coeff.matrixCost a) + 6 ∧
      Function.Injective p ∧
      ∀ (G : Type) [AddCommGroup G] (x : Fin V → G),
        ((∀ i, ∑ j, a i j • x j = 0) ↔
          ∃! g : Grid 3 (Fin D) → G, (Lines g ∧ Q4.Supported M g) ∧
            (fun j => g (p j).val) = x) ∧
        (∀ g : Grid 3 (Fin D) → G, Lines g → Q4.Supported M g →
          (fun j => g (p j).val) = x → ∀ i, ∑ j, a i j • x j = 0) := by
  obtain ⟨r,v,row,read,hr,hv,_,hi,h⟩ := Coeff.compile_sparse (q:=3) a (by decide)
  let p := SignedRows.read row
  refine ⟨SignedRows.dim r v 3,SignedRows.mask row,p ∘ read,?_,
    (SignedRows.read_inj row).comp hi,?_⟩
  · unfold SignedRows.dim
    have h₁ := Nat.clog_mono_right 2 hv
    have h₂ := Nat.clog_mono_right 2 hr
    have h₃ : Nat.clog 2 3 = 2 := by decide
    rw [h₃]
    omega
  · intro G _ x
    obtain ⟨he,huniq⟩ := h G
    have hf := SignedRows.lift_iff (G:=G) row
    have hfuniq := SignedRows.unique (G:=G) row
    have back (g : Grid 3 (Fin (SignedRows.dim r v 3)) → G)
        (hg : Lines g ∧ Q4.Supported (SignedRows.mask row) g)
        (hgx : (fun j => g (p (read j)).val) = x) :
        ∀ i, ∑ j, a i j • x j = 0 := by
      apply (he x).mpr
      exact ⟨fun j => g (p j).val, (hf _).mpr ⟨g,hg,rfl⟩,hgx⟩
    constructor
    · constructor
      · intro hx
        obtain ⟨z,hz,hread⟩ := (he x).mp hx
        obtain ⟨g,hg,hgp⟩ := (hf z).mp hz
        refine ⟨g,⟨hg,?_⟩,?_⟩
        · exact (congrArg (fun y => y ∘ read) hgp).trans hread
        · intro w hw
          apply hfuniq _ _ hw.1 hg
          apply huniq
          · exact (hf _).mpr ⟨w,hw.1,rfl⟩
          · exact (hf _).mpr ⟨g,hg,rfl⟩
          · exact hw.2.trans ((congrArg (fun y => y ∘ read) hgp).trans hread).symm
      · rintro ⟨g,⟨hg,hgx⟩,_⟩
        exact back g hg hgx
    · exact fun g hl hs => back g ⟨hl,hs⟩

/-- Ternary universality with signed sums coexists with the obstruction
to forward signed-copy encoding at two independent input coordinates. -/
theorem ternary_separation :
    MatrixUniversal 3 ∧ ∀ d : ℕ, ¬ Free.Feasible 3 d 2 ℤ := by
  refine ⟨ternary_matrix_universal,?_⟩
  intro d h
  have h' := Free.feasible_three_iff.mp h
  omega

#print axioms alphabet_threshold
#print axioms universal_fg_threshold
#print axioms fg_iff_incidence_D16
#print axioms ternary_sparse_dimension
#print axioms ternary_separation
end GQ
