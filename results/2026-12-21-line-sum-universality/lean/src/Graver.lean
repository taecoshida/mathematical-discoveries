import IsoEquiv

namespace Q4
variable {A B : Type*}

/-- The first vector lies in the same closed orthant and is no larger
in absolute value at each coordinate. -/
def Conformal (z y : A → ℤ) : Prop :=
  ∀ i, 0 ≤ z i * y i ∧ |z i| ≤ |y i|

/-- A minimal nonzero element of the integer kernel in conformal order. -/
def Graver (K : (A → ℤ) → Prop) (y : A → ℤ) : Prop :=
  K y ∧ y ≠ 0 ∧ ∀ z, K z → z ≠ 0 → Conformal z y → z = y

theorem Conformal.supported {z y : A → ℤ} (h : Conformal z y) : Supported y z := by
  intro i hi
  have hle := (h i).2
  rw [hi, abs_zero] at hle
  exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))

/-- At each output position one choice works simultaneously for all inputs. -/
def SignedCopy (F : (A → ℤ) → B → ℤ) : Prop :=
  ∀ x, (∀ y, F y x = 0) ∨
    ∃ i, (∀ y, F y x = y i) ∨ (∀ y, F y x = -y i)

theorem SignedCopy.zero {F : (A → ℤ) → B → ℤ} (hs : SignedCopy F) : F 0 = 0 := by
  funext x
  rcases hs x with e|⟨i,e|e⟩ <;> simp [e]

theorem signedCopy_conformal_iff (F : (A → ℤ) → B → ℤ) (read : A → B)
    (hslot : SignedCopy F) (hread : ∀ y i, F y (read i) = y i) (z y : A → ℤ) :
    Conformal (F z) (F y) ↔ Conformal z y := by
  constructor
  · intro h i
    simpa only [hread] using h (read i)
  · intro h x
    rcases hslot x with e|⟨i,e|e⟩
    · simp [e]
    · simpa only [e] using h i
    · simpa only [e,neg_mul_neg,abs_neg] using h i

/-- The target predicate L is unrestricted. A conformal competitor
automatically vanishes outside the mask, where the integer inverse applies. -/
theorem signedCopy_graver_iff (F : (A → ℤ) → B → ℤ) (read : A → B)
    (K : (A → ℤ) → Prop) (L : (B → ℤ) → Prop) (M : B → ℤ)
    (hslot : SignedCopy F) (hread : ∀ y i, F y (read i) = y i)
    (hforward : ∀ y, K y → L (F y)) (hsupp : ∀ y, Supported M (F y))
    (hinverse : ∀ g, L g → Supported M g → ∃ z, K z ∧ g = F z)
    (y : A → ℤ) : Graver L (F y) ↔ Graver K y := by
  have inj : Function.Injective F := by
    intro a b h
    funext i
    simpa only [hread] using congrFun h (read i)
  have nz (a : A → ℤ) : F a ≠ 0 ↔ a ≠ 0 := by
    rw [← hslot.zero, Ne, inj.eq_iff]
  constructor
  · rintro ⟨hy,hn,hm⟩
    obtain ⟨a,ha,he⟩ := hinverse _ hy (hsupp y)
    refine ⟨(inj he).symm ▸ ha, (nz y).mp hn, ?_⟩
    intro z hz hne hc
    exact inj (hm _ (hforward z hz) ((nz z).mpr hne)
      ((signedCopy_conformal_iff F read hslot hread z y).mpr hc))
  · rintro ⟨hy,hn,hm⟩
    refine ⟨hforward y hy,(nz y).mpr hn,?_⟩
    intro g hg hne hc
    obtain ⟨z,hz,rfl⟩ := hinverse g hg (fun x hx => hc.supported x (hsupp y x hx))
    exact congrArg F (hm z hz ((nz z).mp hne)
      ((signedCopy_conformal_iff F read hslot hread z y).mp hc))

variable {R V : ℕ}

theorem flat_signedCopy (row : RowMap R V) : SignedCopy (flatW row) := by
  intro x
  rcases flat_slot row x with e|⟨i,e|e⟩
  · exact .inl (e ℤ)
  · exact .inr ⟨i,.inl (e ℤ)⟩
  · exact .inr ⟨i,.inr (e ℤ)⟩

theorem flat_conformal_iff (row : RowMap R V) (z y : Fin V → ℤ) :
    Conformal (flatW row z) (flatW row y) ↔ Conformal z y :=
  signedCopy_conformal_iff _ (readPoint (R:=R)) (flat_signedCopy row) (flat_probe row) z y

theorem flat_graver_iff (row : RowMap R V) (y : Fin V → ℤ) :
    Graver Lines (flatW row y) ↔ Graver (RowLaws row) y :=
  signedCopy_graver_iff _ (readPoint (R:=R)) _ _ (flatMask row)
    (flat_signedCopy row) (flat_probe row) (flat_lines row) (flat_supported row)
    (flat_inverse_int row) y

#print axioms signedCopy_graver_iff
#print axioms flat_conformal_iff
#print axioms flat_graver_iff
end Q4
