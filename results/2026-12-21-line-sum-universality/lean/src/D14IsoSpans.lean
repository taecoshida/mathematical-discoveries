import D14IsoLocal
import IsoForwardLocal
namespace Q4
variable {R V : ℕ} {S : Type} [CommRing S]

theorem sign_sq_ring (a : ℤ) (h : |a| = 1) : (a : S) * (a : S) = 1 := by
  rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp h with h|h <;> rw [h] <;> simp

theorem sign_cancel_ring (a : ℤ) (h : |a| = 1) {x y : S} (he : x * (a : S) = y * (a : S)) : x = y := by
  have he' := congrArg (fun z => z * (a : S)) he
  simpa only [mul_assoc, sign_sq_ring a h, mul_one] using he'
theorem rowTensor_span_ring (r : Fin R) (u : Fin 4 → ℤ)
    (g : Grid (CAxes R V) → S) (hl : Lines g) (hs : Supported (rowTensor r u) g) :
    ∃ z : Fin 4 → S, Supported u z ∧ z 0 + z 1 + z 2 + z 3 = 0 ∧
      ∀ x, g x = rowTensor r z x := by
  obtain ⟨a,ha,haS,he⟩ := tensor_span_ring (gate u) (rlo r) (rhi r) (r_ne r) g hl hs
  obtain ⟨z,hsum,hz,he'⟩ := gate_span_ring u a ha haS
  refine ⟨z,hz,hsum,?_⟩
  intro x
  rw [he,he']
  rfl

theorem varBase_span_aux_ring (v : Fin V) (g : Grid (CAxes R V) → S)
    (hl : Lines g) (hs : Supported (varBase (S := ℤ) v) g) :
    ∃ y : S, ∀ x, g x = y * (varBase v x : S) := by
  obtain ⟨a,ha,haS,he⟩ := tensor_span_ring (coreQ (S:=ℤ)) (vlo v) (vhi v) (v_ne v) g hl hs
  obtain ⟨c,hc⟩ := box_span_ring qlo qhi qlo_ne_qhi a ha haS
  have h := hc qlo
  simp at h
  rw [← h] at hc
  refine ⟨a qlo,?_⟩
  intro x
  rw [he]
  change a (left x) * varAddr v (right x) = a qlo * (coreQ (left x) * varAddr v (right x))
  rw [hc (left x)]
  change a qlo * coreQ (left x) * varAddr v (right x) = _
  rw [mul_assoc]

theorem concrete_var_span_ring (row : RowMap R V) (w : Fin V → ℤ)
    (v : Fin V) (g : Grid (CAxes R V) → S) (hl : Lines g)
    (hs : Supported ((concreteData row w).varB v) g) :
    ∃ y : S, ∀ x, g x = y * ((concreteData row w).varB v x : S) := by
  obtain ⟨y,hy⟩ := varBase_span_aux_ring v g hl hs
  refine ⟨y,?_⟩
  intro x
  rw [hy]
  change y * (varBase (S:=S) v x) = y * ((varBase (S:=ℤ) v x : ℤ) : S)
  simp only [varBase,tensor,coreQ,varAddr,Int.cast_mul]
  rw [Iso.cast_box _ _ _ S, Iso.cast_box _ _ _ S]

theorem wireBase_span_aux_ring (row : RowMap R V) (e : Fin R × Fin 4)
    (g : Grid (CAxes R V) → S) (hl : Lines g)
    (hs : Supported (wireBase (S:=ℤ) row e) g) :
    ∃ t : S, ∀ x, g x = t * (wireBase row e x : S) := by
  rcases e with ⟨r,j⟩
  cases he : row r j with
  | none =>
    refine ⟨0,?_⟩
    intro x
    rw [hs x (by simp [wireBase,he])]
    simp
  | some p =>
    obtain ⟨v,b⟩ := p
    have ht : Supported (tensor (coreP (S:=ℤ) j)
      (box (hlo r v j) (hhi r v j (route r v j b)))) g := by
      intro x hx
      apply hs
      simp [wireBase,he,wireBaseAt,wireAddr,hx]
    obtain ⟨a,ha,haS,heg⟩ := tensor_span_ring (coreP (S:=ℤ) j) _ _ (h_ne r v j _) g hl ht
    obtain ⟨c,hc⟩ := box_span_ring (probe j) (other j) (probe_ne_other j) a ha haS
    have h := hc (probe j)
    simp at h
    rw [← h] at hc
    refine ⟨a (probe j) * (wireSign r v j b : S),?_⟩
    intro x
    rw [heg]
    have hn : (wireSign r v j b : S) * (wireSign r v j b : S) = 1 := sign_sq_ring _ (wireSign_abs_local r v j b)
    change a (left x) * wireAddr r v j (route r v j b) (right x) =
      a (probe j) * (wireSign r v j b : S) * wireBase row (r,j) x
    rw [hc (left x)]
    simp only [wireBase,he,wireBaseAt,tensor]
    change a (probe j) * coreP j (left x) * wireAddr r v j (route r v j b) (right x) =
      a (probe j) * (wireSign r v j b : S) *
        ((wireSign r v j b : S) * (coreP j (left x) * wireAddr r v j (route r v j b) (right x)))
    calc
      _ = a (probe j) * ((wireSign r v j b : S) * (wireSign r v j b : S)) * (coreP j (left x) * wireAddr r v j (route r v j b) (right x)) := by rw [hn,mul_one]; ring
      _ = _ := by ring

theorem concrete_wire_span_ring (row : RowMap R V) (w : Fin V → ℤ)
    (e : Fin R × Fin 4) (g : Grid (CAxes R V) → S) (hl : Lines g)
    (hs : Supported ((concreteData row w).wireB e) g) :
    ∃ t : S, ∀ x, g x = t * ((concreteData row w).wireB e x : S) := by
  obtain ⟨t,ht⟩ := wireBase_span_aux_ring row e g hl hs
  refine ⟨t,?_⟩
  intro x
  rw [ht]
  change t * (wireBase (S:=S) row e x) = t * ((wireBase (S:=ℤ) row e x : ℤ) : S)
  rcases e with ⟨r,j⟩
  cases he : row r j with
  | none => simp [wireBase,he]
  | some p =>
    obtain ⟨v,b⟩ := p
    simp only [wireBase,he,wireBaseAt,tensor,coreP,wireAddr,Int.cast_mul]
    rw [Iso.cast_box _ _ _ S, Iso.cast_box _ _ _ S]
    congr 2


#print axioms rowTensor_span_ring
#print axioms concrete_var_span_ring
#print axioms concrete_wire_span_ring
end Q4
