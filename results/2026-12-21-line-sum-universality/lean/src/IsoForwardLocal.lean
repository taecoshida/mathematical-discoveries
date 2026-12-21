import IsoForwardDefs

namespace Q4
namespace Iso
variable {R V : ℕ}
abbrev Fam (V : ℕ) := (S : Type) → [CommRing S] → (Fin V → S) → S
def Slot (f : Fam V) : Prop :=
  (∀ (S : Type) [CommRing S] (y : Fin V → S), f S y = 0) ∨
    ∃ v, (∀ (S : Type) [CommRing S] (y : Fin V → S), f S y = y v) ∨
      (∀ (S : Type) [CommRing S] (y : Fin V → S), f S y = -y v)

theorem Slot.neg {f : Fam V} (h : Slot f) : Slot (fun S _ y => -f S y) := by
  rcases h with h|⟨v,h|h⟩
  · left; intros; simp [h]
  · exact .inr ⟨v, .inr (by intros; simp [h])⟩
  · exact .inr ⟨v, .inl (by intros; simp [h])⟩

theorem Slot.mul {f : Fam V} (h : Slot f) (a : ℤ) (ha : a = 0 ∨ |a| = 1) :
    Slot (fun S _ y => f S y * (a : S)) := by
  have h' : a = 0 ∨ a = 1 ∨ a = -1 := ha.imp_right (abs_eq (by decide : (0:ℤ) ≤ 1)).mp
  rcases h' with rfl|rfl|rfl
  · left; intros; simp
  · simpa using h
  · simpa using h.neg

theorem cast_box {I : Type} [Fintype I] (l u x : Grid I) (S : Type) [CommRing S] :
    ((box l u x : ℤ) : S) = box l u x := by
  simp [box,pair,Int.cast_prod,apply_ite (Int.cast : ℤ → S)]

theorem slot_row (r : Fin 4 → Option (Fin V × Bool)) (j : Fin 4) :
    Slot (fun _ _ y => rowEval r y j) := by
  cases he : r j with
  | none => left; intros; simp [rowEval,he]
  | some p =>
    obtain ⟨v,b⟩ := p
    right; refine ⟨v,?_⟩
    cases b
    · right; intros; simp [rowEval,he]
    · left; intros; simp [rowEval,he]

theorem slot_gate (r : Fin 4 → Option (Fin V × Bool)) (x : Grid (Fin 3)) :
    Slot (fun _ _ y => gate (rowEval r y) x) := by
  let _ : AddGroup (Fam V) := @Pi.addGroup Type (fun S => CommRing S → (Fin V → S) → S) (fun S => @Pi.addGroup (CommRing S) (fun _ => (Fin V → S) → S) (fun _ => inferInstance))
  let f : Fin 4 → Fam V := fun j _ _ y => rowEval r y j
  have e (S : Type) [CommRing S] (y : Fin V → S) :
      gate (rowEval r y) x = gate f x S y :=
    gate_map f (fun a => a S y) rfl (fun _ => rfl) x
  rcases gate_values f x with h|⟨j,h|h⟩
  · left; intro S _ y; exact (e S y).trans (by rw [h]; rfl)
  · have e' : (fun (S : Type) [CommRing S] (y : Fin V → S) => gate (rowEval r y) x) = f j := by
      funext S _ y; rw [e,h]
    rw [e']; exact slot_row r j
  · have e' : (fun (S : Type) [CommRing S] (y : Fin V → S) => gate (rowEval r y) x) = -f j := by
      funext S _ y; rw [e,h]
    rw [e']; exact (slot_row r j).neg

theorem slot_f (row : RowMap R V) (k : Fin R ⊕ Fin V) (x : Grid (CAxes R V)) :
    Slot (fun _ _ y => fComp row y k x) := by
  cases k with
  | inl r =>
    simpa only [fComp,rowRef,rowTensor,tensor,rowAddr,cast_box] using
      (slot_gate (row r) (left x)).mul _ (box_abs (rlo r) (rhi r) (right x))
  | inr v =>
    have h : Slot (V := V) (fun _ _ y => y v) := .inr ⟨v,.inl (by intros; rfl)⟩
    simpa only [fComp,varBase,tensor,coreQ,varAddr,Int.cast_mul,cast_box] using
      h.mul _ (varBase_abs v x)

theorem slot_h (row : RowMap R V) (e : Fin R × Fin 4) (x : Grid (CAxes R V)) :
    Slot (fun _ _ y => hComp row y e x) := by
  obtain ⟨r,j⟩ := e
  cases he : row r j with
  | none => left; intros; simp [hComp,occValue,he]
  | some p =>
    obtain ⟨v,b⟩ := p
    have h : Slot (V := V) (fun _ _ y => y v) := .inr ⟨v,.inl (by intros; rfl)⟩
    simpa only [hComp,occValue,he,wireBase,wireBaseAt,tensor,coreP,wireAddr,
      Int.cast_id,Int.cast_mul,cast_box] using h.mul _ (wireBaseAt_abs r v j b x)
end Iso
end Q4
