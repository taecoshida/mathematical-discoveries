import IsoForward
import IsoInverse
import QFlatten

namespace Q4
variable {R V : ℕ}
abbrev FlatDim (R V : ℕ) := 11 + Nat.clog 2 R + Nat.clog 2 V

noncomputable def flatAxes (R V : ℕ) :
    Option (CAxes R V) ≃ Fin (FlatDim R V) :=
  Fintype.equivFinOfCardEq (axes_card R V)

noncomputable def flatW (row : RowMap R V) {S : Type} [CommRing S]
    (y : Fin V → S) (x : Grid (Fin (FlatDim R V))) : S :=
  isoW row y (x ∘ flatAxes R V)

noncomputable def flatMask (row : RowMap R V) : Grid (Fin (FlatDim R V)) → ℤ :=
  flatW row (fun _ => 1)

noncomputable def readPoint (v : Fin V) : Grid (Fin (FlatDim R V)) :=
  extend (join qlo (vlo (R:=R) v)) 0 ∘ (flatAxes R V).symm

theorem flat_probe (row : RowMap R V) {S : Type} [CommRing S]
    (y : Fin V → S) (v : Fin V) : flatW row y (readPoint (R:=R) v) = y v := by
  simpa [flatW,readPoint,Function.comp_def] using isoW_probe row v y

theorem flat_slot (row : RowMap R V) (x : Grid (Fin (FlatDim R V))) :
    (∀ (S : Type) [CommRing S] (y : Fin V → S), flatW row y x = 0) ∨
      ∃ v, (∀ (S : Type) [CommRing S] (y : Fin V → S), flatW row y x = y v) ∨
        (∀ (S : Type) [CommRing S] (y : Fin V → S), flatW row y x = -y v) :=
  isoW_slot row (x ∘ flatAxes R V)

theorem flat_lines (row : RowMap R V) {S : Type} [CommRing S]
    (y : Fin V → S) (hy : RowLaws row y) :
    Lines (flatW row y) := lines_reindex (flatAxes R V) (isoW_lines row y hy)

theorem flat_supported (row : RowMap R V) {S : Type} [CommRing S] (y : Fin V → S) :
    Supported (flatMask row) (flatW row y) := by
  intro x hx
  apply isoW_supported row y (x ∘ flatAxes R V)
  simpa [flatMask,flatW,isoW_mask] using hx

theorem flat_support_iff (row : RowMap R V) {S T : Type} [CommRing S] [CommRing T]
    (y : Fin V → S) (z : Fin V → T) :
    Supported (flatW row y) (flatW row z) ↔ Supported y z := by
  constructor
  · intro h v hv
    rw [← flat_probe (R:=R) row z v]
    apply h
    rwa [flat_probe]
  · intro h x hx
    exact (isoW_support_iff row y z).2 h _ hx

theorem flat_inverse_rat (row : RowMap R V) (g : Grid (Fin (FlatDim R V)) → ℚ)
    (hg : Lines g) (hs : Supported (flatMask row) g) :
    ∃ y : Fin V → ℚ, RowLaws row y ∧ g = flatW row y := by
  let e := flatAxes R V
  obtain ⟨y,hy,he⟩ := iso_inverse row (fun x => g (x ∘ e.symm))
    (lines_reindex e.symm hg) (fun x hx => hs _ (by simpa [flatMask,flatW,e,Function.comp_def,isoW_mask] using hx))
  refine ⟨y,hy,funext fun x => ?_⟩
  simpa [flatW,e,Function.comp_def] using congrFun he (x ∘ e)

theorem flat_cast (row : RowMap R V) (y : Fin V → ℤ) (x : Grid (Fin (FlatDim R V))) :
    ((flatW row y x : ℤ) : ℚ) = flatW row (fun v => (y v : ℚ)) x := isoW_cast row y _

theorem flat_inverse_int (row : RowMap R V) (g : Grid (Fin (FlatDim R V)) → ℤ)
    (hg : Lines g) (hs : Supported (flatMask row) g) :
    ∃ y : Fin V → ℤ, RowLaws row y ∧ g = flatW row y := by
  obtain ⟨z,hz,he⟩ := flat_inverse_rat row (fun x => (g x : ℚ)) (lines_cast hg)
    (fun x hx => by simp [hs x hx])
  let y : Fin V → ℤ := fun v => g (readPoint (R:=R) v)
  have ey (v : Fin V) : (y v : ℚ) = z v := by
    simpa [y,flat_probe] using congrFun he (readPoint (R:=R) v)
  refine ⟨y,?_,funext fun x => ?_⟩
  · intro r
    apply Int.cast_injective (α := ℚ)
    have ev (j : Fin 4) : ((rowEval (row r) y j : ℤ) : ℚ) = rowEval (row r) z j := by
      rcases h : row r j with _|⟨v,b⟩
      · simp [rowEval,h]
      · cases b <;> simp [rowEval,h,ey]
    push_cast
    rw [ev,ev,ev,ev]
    exact hz r
  · apply Int.cast_injective (α:=ℚ)
    rw [flat_cast]
    simpa only [ey] using congrFun he x

#print axioms flat_slot
#print axioms flat_support_iff
#print axioms flat_inverse_rat
#print axioms flat_inverse_int
end Q4
