import QConcreteLocal
import QConcreteOverlap
import QProbe
import QFlatten
import QRecurrence
import QDimensions
import QThreshold
import QUpper

namespace Q4
variable {R V : ℕ}

theorem concrete_valid (row : RowMap R V) (w : Fin V → ℤ)
    (hl : RowLaws row w) (hw : ∀ v, w v ≠ 0) :
    (concreteData row w).Valid := by
  constructor
  · exact concrete_F_lines row w hl
  · exact concrete_H_lines row w
  · intro k l hn
    rw [cdata_Fcomp, cdata_Fcomp]
    exact concrete_fsep k l hn
  · intro k l hn
    rw [cdata_Hcomp, cdata_Hcomp]
    exact concrete_hsep k l hn
  · intro k e x hf hh
    simp only [cdata_Fcomp,cdata_Hcomp] at *
    exact concrete_overlap k e x hf hh
  · exact concrete_F_values row w
  · exact concrete_H_values row w
  · exact concrete_attain row w
  · exact concrete_row_span row w
  · exact concrete_var_span row w
  · exact concrete_wire_span row w
  · exact concrete_scale row w
  · intro r j v b he
    simp only [cdata_Fcomp,cdata_Hcomp]
    exact concrete_probe row w hw r j v b he

/-- The arbitrary full-support primitive signed four-term kernel is realized in the
literal four-ary axis-line grid, preserving all nonzero magnitudes. -/
theorem general_realization (row : RowMap R V) (w : Fin V → ℤ)
    (hl : RowLaws row w) (hw : ∀ v, w v ≠ 0) (hp : Primitive w)
    (hk : ∀ z : Fin V → ℚ, RowLaws row z → ∃ k : ℚ, ∀ v, z v = k * (w v : ℚ)) :
    ∃ f : Grid (Fin (11 + Nat.clog 2 R + Nat.clog 2 V)) → ℤ,
      Lines f ∧ Circuit (fun x => (f x : ℚ)) ∧ Primitive f ∧ Magnitudes f w := by
  exact realization_flatten ((concreteData row w).assemble (concrete_valid row w hl hw) hw hp hk)

/-- Attained exact minimum and maximum, with rational support-minimality. -/
theorem exact_profile (n : ℕ) :
    ∃ f : Grid (Fin (11 + Nat.clog 2 (n+1) + Nat.clog 2 (n+2))) → ℤ,
      Profile (2^n) (2^(n+1)) f := by
  obtain ⟨f,hf⟩ := general_realization (Rec.row n) (Rec.w n) (Rec.laws n)
    (Rec.nonzero) (Rec.primitive n) (Rec.ker)
  exact ⟨f, profile_of_realization hf (Rec.min_attained n) (Rec.max_attained n) Rec.abs_bounds⟩

/-- Explicit doubly exponential lower bound in every dimension at least 12. -/
theorem exact_growth (D : ℕ) (hd : 12 ≤ D) :
    ∃ f : Grid (Fin D) → ℤ,
      Profile (2^(2^((D-12)/2)-1 : ℕ)) (2^(2^((D-12)/2) : ℕ)) f :=
  growth_from_realization exact_profile D hd

#print axioms general_realization
#print axioms exact_profile
#print axioms exact_growth
end Q4
