import D15SparseUniversal
import D15SmithFG
import D16BinaryPresentation

namespace GQ
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

/-- A row-system realization interface, with uniqueness and all-groups scope. -/
def RowsUniversal (q : ℕ) : Prop :=
  ∀ (R V : ℕ) (row : Fin R → Fin 3 → Option (Fin V × Bool)),
    ∃ (D : ℕ) (M : Grid q (Fin D) → ℤ) (read : Fin V → Pres.Cell M),
      Function.Injective read ∧
      ∀ (S : Type) [AddCommGroup S],
        (∀ x : Fin V → S, RowLaws row x ↔
          ∃ g : Grid q (Fin D) → S, (Lines g ∧ Q4.Supported M g) ∧
            (fun j => g (read j).val) = x) ∧
        ∀ g w : Grid q (Fin D) → S,
          Lines g ∧ Q4.Supported M g → Lines w ∧ Q4.Supported M w →
          (fun j => g (read j).val) = (fun j => w (read j).val) → g = w

def MatrixUniversal (q : ℕ) : Prop :=
  ∀ (R V : ℕ) (a : Fin R → Fin V → ℤ),
    ∃ (D : ℕ) (M : Grid q (Fin D) → ℤ) (read : Fin V → Pres.Cell M),
      Function.Injective read ∧
      (∀ (G : Type) [AddCommGroup G] (x : Fin V → G),
        ((∀ i, ∑ j, a i j • x j = 0) ↔
        ∃! g : Grid q (Fin D) → G, (Lines g ∧ Q4.Supported M g) ∧
          (fun j => g (read j).val) = x) ∧
        (∀ g : Grid q (Fin D) → G, Lines g → Q4.Supported M g →
          (fun j => g (read j).val) = x → ∀ i, ∑ j, a i j • x j = 0)) ∧
      ∃ E : Pres.Presented (Pres.matrixRel a) ≃+ Pres.Presented (Pres.maskRel M),
        ∀ j, E (Pres.gen _ j) = Pres.gen _ (read j)

theorem rows_to_matrix {q : ℕ} (H : RowsUniversal q) : MatrixUniversal q := by
  intro R V a
  obtain ⟨r,v,row,read,_,_,_,hi,h⟩ := Coeff.compile_sparse (q:=3) a (by decide)
  obtain ⟨D,M,p,hp,hu⟩ := H r v row
  refine ⟨D,M,p ∘ read,hp.comp hi,?_,?_⟩
  · intro G _ x
    obtain ⟨he,huniq⟩ := h G
    obtain ⟨hf,hfuniq⟩ := hu G
    have back (g : Grid q (Fin D) → G) (hg : Lines g ∧ Q4.Supported M g)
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
  · obtain ⟨f,hf⟩ := Pres.equiv_of_read (Pres.matrixRel a) (Pres.rowRel row) read (by
      simpa only [Pres.sol_row,Pres.sol_matrix] using h)
    obtain ⟨g,hg⟩ := Pres.equiv_of_read (Pres.rowRel row) (Pres.gridRel M)
      (fun j => (p j).val) (by
      simpa only [Pres.sol_row,Pres.sol_grid,Function.comp_def] using hu)
    obtain ⟨e,he⟩ := Pres.remove_zero M
    refine ⟨(f.trans g).trans e.symm,?_⟩
    intro j
    apply e.injective
    simp only [AddEquiv.trans_apply,AddEquiv.apply_symm_apply,hf,hg]
    exact (he _).symm

theorem matrix_universal_ge_four {q : ℕ} (hq : 4 ≤ q) : MatrixUniversal q := by
  intro R V a
  obtain ⟨D,M,p,_,h⟩ := matrix_universal_sparse_D15 hq a
  exact ⟨D,M,p,h⟩

theorem universal_coker_of_matrix {q : ℕ} (H : MatrixUniversal q)
    {R V : ℕ} (a : Fin R → Fin V → ℤ) :
    ∃ (D : ℕ) (m : Grid q (Fin D) → ℤ),
      Nonempty (Pres.TransposeCoker a ≃+ Pres.TransposeCoker (Pres.incidence m)) := by
  obtain ⟨D,m,_,_,_,e,_⟩ := H R V a
  refine ⟨D,m,?_⟩
  unfold Pres.TransposeCoker
  rw [Pres.transpose_range,Pres.transpose_range]
  exact ⟨((Pres.matrixToSpan a).symm.trans e).trans (Pres.maskToSpan m)⟩

theorem fg_iff_of_matrix {q : ℕ} (H : MatrixUniversal q) (G : Type*) [AddCommGroup G] :
    IsAddFG G ↔ ∃ (D : ℕ) (m : Grid q (Fin D) → ℤ),
      Nonempty (G ≃+ Pres.TransposeCoker (Pres.incidence m)) := by
  constructor
  · intro h
    obtain ⟨_,_,a,⟨e⟩⟩ := fg_transpose_presentation G
    obtain ⟨D,m,⟨f⟩⟩ := universal_coker_of_matrix H a
    exact ⟨D,m,⟨e.trans f⟩⟩
  · rintro ⟨D,m,⟨e⟩⟩
    apply Module.Finite.iff_addGroup_fg.mp
    exact Module.Finite.of_surjective e.symm.toAddMonoidHom.toIntLinearMap e.symm.surjective

#print axioms rows_to_matrix
#print axioms fg_iff_of_matrix
end GQ
