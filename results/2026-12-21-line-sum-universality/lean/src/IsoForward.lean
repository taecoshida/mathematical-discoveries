import IsoForwardSum
namespace Q4
open Iso
variable {R V : ℕ} (row : RowMap R V)

theorem isoW_lines {S : Type} [CommRing S] (y : Fin V → S) (h : RowLaws row y) :
    Lines (isoW row y) := by
  apply layer_lines
  · apply separated_sum_lines (fComp row y)
    rintro (r|v)
    · exact rowTensor_lines r _ (h r)
    · exact lines_const_mul _ (varBase_lines v)
  · apply separated_sum_lines (hComp row y)
    intro e
    exact lines_const_mul _ (wireBase_lines row e)

theorem isoW_probe (v : Fin V) {S : Type} [CommRing S] (y : Fin V → S) :
    isoW row y (extend (join qlo (vlo v)) 0) = y v := by
  let x : Grid (CAxes R V) := join qlo (vlo v)
  have he := slot_sum_at (V := V) (fun k _ _ z => fComp row z k x)
    (fun k => slot_f row k x)
    (fun k l h => separated_point (concrete_fsep k l h) x) (.inr v)
    (by simp [x,fComp,varBase,coreQ,varAddr]) S y
  simpa [isoW,x,fComp,varBase,coreQ,varAddr] using he

theorem isoW_slot (x : Grid (Option (CAxes R V))) :
    (∀ (S : Type) [CommRing S] (y : Fin V → S), isoW row y x = 0) ∨
      ∃ v, (∀ (S : Type) [CommRing S] (y : Fin V → S), isoW row y x = y v) ∨
        (∀ (S : Type) [CommRing S] (y : Fin V → S), isoW row y x = -y v) := by
  have hf := slot_sum (V := V) (fun k _ _ z => fComp row z k (restrict x))
    (fun k => slot_f row k _)
    (fun k l h => separated_point (concrete_fsep k l h) (restrict x))
  have hh := slot_sum (V := V) (fun e _ _ z => hComp row z e (restrict x))
    (fun e => slot_h row e _)
    (fun k l h => separated_point (concrete_hsep k l h) (restrict x))
  have hd := slot_sub hh hf (fun w hn hm =>
    (separated_sum_overlap (concrete_fsep (row := row) (w := w)) concrete_hsep concrete_overlap _ hm hn).symm)
  change Slot (fun _ _ y => isoW row y x)
  unfold isoW layer
  by_cases h0 : x none = 0
  · simp only [ite_eq_left h0]; exact hf
  simp only [ite_eq_right h0]
  by_cases h1 : x none = 1
  · simp only [ite_eq_left h1]; exact hh.neg
  simp only [ite_eq_right h1]
  by_cases h2 : x none = 2
  · simp only [ite_eq_left h2]; exact hd
  · left; intros; simp [h2]

theorem isoW_mask : isoMask row = isoW row (fun _ => (1 : ℤ)) := by
  simp only [isoMask,GlueData.W,cdata_Fcomp,cdata_Hcomp,isoW]

theorem isoW_supported {S : Type} [CommRing S] (y : Fin V → S) :
    Supported (isoMask row) (isoW row y) := by
  rw [isoW_mask]
  intro x hx
  exact Slot.zero (f := fun _ _ y => isoW row y x) (isoW_slot row x) hx S y

theorem isoW_support_iff {S T : Type} [CommRing S] [CommRing T]
    (y : Fin V → S) (z : Fin V → T) :
    Supported (isoW row y) (isoW row z) ↔ Supported y z := by
  constructor
  · intro h v hv
    simpa only [isoW_probe] using h (extend (join qlo (vlo v)) 0) (by rw [isoW_probe,hv])
  · intro h x hx
    rcases isoW_slot row x with e|⟨v,e|e⟩
    · exact e T z
    · rw [e] at hx; rw [e,h v hx]
    · rw [e,neg_eq_zero] at hx; rw [e,h v hx,neg_zero]

theorem isoW_cast (w : Fin V → ℤ) (x : Grid (Option (CAxes R V))) :
    ((isoW row w x : ℤ) : ℚ) = isoW row (fun v => (w v : ℚ)) x := by
  rcases isoW_slot row x with e|⟨v,e|e⟩ <;> simp [e]

end Q4
