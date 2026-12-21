import D16RowsLift
import D16Face
namespace GQ.SignedRows
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
variable {R V W : ℕ} (row : Rows R V W)
theorem embedded_inj : Function.Injective (embedded (R:=R) (V:=V) (W:=W)) := by
  intro u w h
  apply (embedded_hits u w).mp
  rw [h,embedded_hits]
theorem permitted (v : Fin V) : mask row (embedded (center v)) ≠ 0 := by
  intro h
  rw [mask_zero] at h
  generalize he : embedded (center v) = z at h
  have hits : Hits z (center v) := by rw [← he,embedded_hits]
  cases h with
  | absent u hu => exact hu (.inl ⟨v,(embedded_inj he).symm⟩)
  | tie i j w b e =>
    have hh : Hits (first w i j b) (node row i j (tip b)) := by
      rw [first,link_node row e]
      cases b <;> simp [fits,tip]
    rw [← he,embedded_hits] at hh
    exact cn row _ _ _ _ hh
  | flip i j w e => exact vertical_center row _ _ _ hits
  | law i => exact slice_center _ _ hits
def read (v : Fin V) : Pres.Cell (mask row) :=
  ⟨embedded (center v),permitted row v⟩
theorem read_inj : Function.Injective (read row) :=
  fun _ _ h => center_inj (embedded_inj (congrArg Subtype.val h))
variable {G : Type} [AddCommGroup G]
theorem inverse (g : Cube R V W 3 → G) (hg : Lines g ∧ Q4.Supported (mask row) g) :
    RowLaws row (fun j => g (read row j).val) ∧
      faceExtend (fill row (fun j => g (read row j).val)) = g := by
  have ha : MissingFaces (mask row) (faceRead g) :=
    (faceExtend_supported _ _).mp (by rw [faceExtend_read _ hg.1]; exact hg.2)
  obtain ⟨hl,he⟩ := recover row ha
  exact ⟨hl,(congrArg faceExtend he).trans (faceExtend_read _ hg.1)⟩
theorem lift_iff (x : Fin V → G) :
    RowLaws row x ↔ ∃ g : Cube R V W 3 → G, (Lines g ∧ Q4.Supported (mask row) g) ∧
      (fun j => g (read row j).val) = x := by
  constructor
  · intro hx
    refine ⟨faceExtend (fill row x),⟨faceExtend_lines _,
      (faceExtend_supported _ _).mpr (fill_missing row x hx)⟩,?_⟩
    funext j
    exact (congrFun (faceRead_extend (fill row x)) (center j)).trans (fill_center row x j)
  · rintro ⟨g,hg,rfl⟩
    exact (inverse row g hg).1
theorem unique (g w : Cube R V W 3 → G) (hg : Lines g ∧ Q4.Supported (mask row) g)
    (hw : Lines w ∧ Q4.Supported (mask row) w)
    (e : (fun j => g (read row j).val) = (fun j => w (read row j).val)) : g = w := by
  have h := (inverse row g hg).2
  rw [e] at h
  exact h.symm.trans (inverse row w hw).2
/-- One ternary mask and distinct probes, independent of the coefficient group.
The dimension is log₂ V rounded up plus twice the rounded-up logs of R and W, plus two. -/
theorem universal :
    ∃ (D : ℕ) (M : Grid 3 (Fin D) → ℤ) (p : Fin V → Pres.Cell M),
      Function.Injective p ∧ ∀ (S : Type) [AddCommGroup S],
        (∀ x : Fin V → S, RowLaws row x ↔
          ∃ g : Grid 3 (Fin D) → S, (Lines g ∧ Q4.Supported M g) ∧
            (fun j => g (p j).val) = x) ∧
        ∀ g w : Grid 3 (Fin D) → S, Lines g ∧ Q4.Supported M g →
          Lines w ∧ Q4.Supported M w → (fun j => g (p j).val) =
            (fun j => w (p j).val) → g = w :=
  ⟨dim R V W,mask row,read row,read_inj row,fun _ _ => ⟨lift_iff row,unique row⟩⟩
#print axioms universal
end
end GQ.SignedRows
