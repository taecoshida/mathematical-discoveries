import QConcreteDefs
import QConcreteSep
import QRouting
import QGateBox
import QWire

namespace Q4
variable {R V : ℕ} {row : RowMap R V} {w : Fin V → ℤ}

theorem concrete_wire_core_nonzero (r : Fin R) (j : Fin 4) (v : Fin V) (b : Bool)
    (he : row r j = some (v,b)) (x : Grid (CAxes R V)) (hh : hComp row w (r,j) x ≠ 0) :
    (coreP j (left x) : ℤ) ≠ 0 := by
  intro hz
  apply hh
  simp [hComp,occValue,wireBase,wireBaseAt,tensor,he,hz]

theorem row_core_nonzero (r : Fin R) (x : Grid (CAxes R V))
    (hf : fComp row w (.inl r) x ≠ 0) :
    gate (rowEval (row r) w) (left x) ≠ 0 := by
  intro hz
  apply hf
  simp [fComp,rowRef,rowTensor,tensor,hz]

theorem var_core_nonzero (v : Fin V) (x : Grid (CAxes R V))
    (hf : fComp row w (.inr v) x ≠ 0) :
    (coreQ (left x) : ℤ) ≠ 0 := by
  intro hz
  apply hf
  simp [fComp,varBase,tensor,hz]

theorem row_addr_match_overlap (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool)
    {x : Grid (Addr R V)}
    (hh : InBox (hlo r v j) (hhi r v j b) x) (hr : InBox (rlo r) (rhi r) x) :
    (rowAddr r x : ℤ) = rowAddr r (rmeet r v j) * wireAddr r v j b x := by
  have h : (rowAddr r x : ℤ) * wireAddr r v j b x = rowAddr r (rmeet r v j) := hr_sign hh hr
  have hne : (wireAddr r v j b x : ℤ) ≠ 0 := (box_ne_zero_iff (A := ℤ)).mpr hh
  have hsq : (wireAddr r v j b x : ℤ) * wireAddr r v j b x = 1 := box_mul_box hne
  calc
    rowAddr r x = rowAddr r x * ((wireAddr r v j b x : ℤ) * wireAddr r v j b x) := by rw [hsq,mul_one]
    _ = (rowAddr r x * (wireAddr r v j b x : ℤ)) * wireAddr r v j b x := by ring
    _ = _ := by rw [h]

theorem var_addr_match_overlap (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool)
    {x : Grid (Addr R V)}
    (hh : InBox (hlo r v j) (hhi r v j b) x) (hv : InBox (vlo v) (vhi v) x) :
    (varAddr v x : ℤ) = varAddr v (vmeet r v j b) * wireAddr r v j b x := by
  have h : (varAddr v x : ℤ) * wireAddr r v j b x = varAddr v (vmeet r v j b) := hv_sign hh hv
  have hne : (wireAddr r v j b x : ℤ) ≠ 0 := (box_ne_zero_iff (A := ℤ)).mpr hh
  have hsq : (wireAddr r v j b x : ℤ) * wireAddr r v j b x = 1 := box_mul_box hne
  calc
    varAddr v x = varAddr v x * ((wireAddr r v j b x : ℤ) * wireAddr r v j b x) := by rw [hsq,mul_one]
    _ = (varAddr v x * (wireAddr r v j b x : ℤ)) * wireAddr r v j b x := by ring
    _ = _ := by rw [h]

theorem concrete_row_overlap (r s : Fin R) (j : Fin 4) (v : Fin V) (b : Bool)
    (he : row r j = some (v,b)) (x : Grid (CAxes R V))
    (hf : fComp row w (.inl s) x ≠ 0) (hh : hComp row w (r,j) x ≠ 0) :
    fComp row w (.inl s) x = hComp row w (r,j) x := by
  have hm₁ := wire_mask (row:=row) (w:=w) r j v b he x hh
  have hm₂ := row_mask (row:=row) (w:=w) s x hf
  have hrs : r = s := hr_eq hm₁ hm₂
  subst s
  have hc := concrete_wire_core_nonzero r j v b he x hh
  have hg := row_core_nonzero r x hf
  have hp : left x = probe j := pbox_gate_overlap _ _ _ hc hg
  have haddr := row_addr_match_overlap r v j (route r v j b) hm₁ hm₂
  simp only [fComp,rowRef,rowTensor,tensor,hComp,occValue,wireBase,he,wireBaseAt, Int.cast_id]
  rw [hp, gate_probe, haddr]
  have h1 : (coreP j (probe j) : ℤ) = 1 := box_at_lo _ _
  rw [h1]
  cases b <;> simp [rowEval,he,wireSign,sigma]

theorem concrete_var_overlap (r : Fin R) (j : Fin 4) (v u : Fin V) (b : Bool)
    (he : row r j = some (v,b)) (x : Grid (CAxes R V))
    (hf : fComp row w (.inr u) x ≠ 0) (hh : hComp row w (r,j) x ≠ 0)
    (hm : wireSign r v j b * (coreP j (qprobe j) : ℤ) =
      coreQ (qprobe j) * varAddr v (vmeet r v j (route r v j b))) :
    fComp row w (.inr u) x = hComp row w (r,j) x := by
  have hm₁ := wire_mask (row:=row) (w:=w) r j v b he x hh
  have hm₂ := var_mask (row:=row) (w:=w) u x hf
  have hvu : v = u := hv_eq hm₁ hm₂
  subst u
  have hc := concrete_wire_core_nonzero r j v b he x hh
  have hq := var_core_nonzero v x hf
  have hp : left x = qprobe j := (pbox_qbox_overlap (R:=ℤ) j _).mp ⟨hc,hq⟩
  have haddr := var_addr_match_overlap r v j (route r v j b) hm₁ hm₂
  simp only [fComp,varBase,tensor,hComp,occValue,wireBase,he,wireBaseAt,Int.cast_id]
  rw [hp,haddr]
  calc
    _ = w v * ((coreQ (qprobe j) * varAddr v (vmeet r v j (route r v j b)) : ℤ) * wireAddr r v j (route r v j b) (right x)) := by ring
    _ = _ := by rw [←hm]; ring


theorem concrete_overlap (k : Fin R ⊕ Fin V) (e : Fin R × Fin 4)
    (x : Grid (CAxes R V))
    (hf : fComp row w k x ≠ 0) (hh : hComp row w e x ≠ 0) :
    fComp row w k x = hComp row w e x := by
  obtain ⟨r,j⟩ := e
  cases he : row r j with
  | none => exact False.elim (hh (by simp [hComp,occValue,he]))
  | some vb =>
    obtain ⟨v,b⟩ := vb
    cases k with
    | inl s => exact concrete_row_overlap r s j v b he x hf hh
    | inr u => exact concrete_var_overlap r j v u b he x hf hh (route_match r v j b)

#print axioms concrete_overlap

end Q4
