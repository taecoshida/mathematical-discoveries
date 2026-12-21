import QWire

namespace Q4

variable {R V : ℕ}

noncomputable def rPoint (r : Fin R) (v : Fin V) (j : Fin 4) : Grid (CAxes R V) :=
  join (probe j) (rmeet r v j)

noncomputable def vPoint (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool) : Grid (CAxes R V) :=
  join (qprobe j) (vmeet r v j (route r v j b))

theorem rowTensor_rPoint {S : Type*} [CommRing S] (r : Fin R) (v : Fin V) (j : Fin 4)
    (z : Fin 4 → S) :
    rowTensor r z (rPoint r v j) = -z j * rowAddr r (rmeet r v j) := by
  rw [rowTensor,rPoint,tensor_join,gate_probe]

theorem wireBaseAt_rPoint (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool) :
    (wireBaseAt r v j b (rPoint r v j) : ℤ) = wireSign r v j b := by
  unfold wireBaseAt rPoint
  rw [tensor_join]
  have hp : (coreP j (probe j) : ℤ) = 1 := box_at_lo _ _
  have hh : (wireAddr r v j (route r v j b) (rmeet r v j) : ℤ) = 1 := h_rmeet_sign _ _ _ _
  rw [hp,hh,mul_one,mul_one]
  rfl

theorem varBase_vPoint (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool) :
    (varBase v (vPoint r v j b) : ℤ) =
      coreQ (qprobe j) * varAddr v (vmeet r v j (route r v j b)) := by
  rw [varBase,vPoint,tensor_join]

theorem wireBaseAt_vPoint (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool) :
    (wireBaseAt r v j b (vPoint r v j b) : ℤ) = varBase v (vPoint r v j b) := by
  unfold wireBaseAt vPoint varBase
  rw [tensor_join,tensor_join]
  have hh : (wireAddr r v j (route r v j b) (vmeet r v j (route r v j b)) : ℤ) = 1 :=
    h_vmeet_sign _ _ _ _
  rw [hh,mul_one]
  exact route_match r v j b

theorem rowTensor_rPoint_nonzero (r : Fin R) (v : Fin V) (j : Fin 4) (z : Fin 4 → ℤ)
    (hz : z j ≠ 0) : rowTensor r z (rPoint r v j) ≠ 0 := by
  rw [rowTensor_rPoint]
  exact mul_ne_zero (neg_ne_zero.mpr hz) (rmeet_sign_ne _ _ _)

theorem varBase_vPoint_nonzero (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool) :
    (varBase v (vPoint r v j b) : ℤ) ≠ 0 := by
  rw [varBase_vPoint]
  exact mul_ne_zero (qbox_qprobe_ne j) (vmeet_sign_ne _ _ _ _)

theorem rowProbe_Q_identity (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool) (z : Fin 4 → ℚ) :
    rowTensor r z (rPoint r v j) =
      (if b then 1 else -1 : ℚ) * z j * ((wireBaseAt r v j b (rPoint r v j) : ℤ) : ℚ) := by
  rw [rowTensor_rPoint,wireBaseAt_rPoint]
  have hc : (rowAddr r (rmeet r v j) : ℚ) = ((rowAddr r (rmeet r v j) : ℤ) : ℚ) :=
    (box_cast _ _ _).symm
  rw [hc]
  unfold wireSign
  push_cast
  cases b <;> simp [sigma]

theorem concrete_probe (row : RowMap R V) (w : Fin V → ℤ) (hw : ∀ v, w v ≠ 0)
    (r : Fin R) (j : Fin 4) (v : Fin V) (b : Bool) (he : row r j = some (v,b)) :
    ∃ p q,
      fComp row w (.inl r) p ≠ 0 ∧ hComp row w (r,j) p ≠ 0 ∧
      fComp row w (.inr v) q ≠ 0 ∧ hComp row w (r,j) q ≠ 0 ∧
      (∀ z : Fin 4 → ℚ, rowTensor r z p =
        (if b then 1 else -1 : ℚ) * z j * ((wireBase row (r,j) p : ℤ) : ℚ)) ∧
      ((wireBase row (r,j) q : ℤ) : ℚ) = ((varBase v q : ℤ) : ℚ) := by
  refine ⟨rPoint r v j, vPoint r v j b, ?_,?_,?_,?_,?_,?_⟩
  · change rowTensor r (rowEval (row r) w) (rPoint r v j) ≠ 0
    apply rowTensor_rPoint_nonzero
    rw [rowEval,he]
    cases b <;> simp [hw]
  · change occValue row w (r,j) * wireBase row (r,j) (rPoint r v j) ≠ 0
    simp only [occValue,wireBase,he,wireBaseAt_rPoint]
    exact mul_ne_zero (hw _) (wireSign_ne _ _ _ _)
  · exact mul_ne_zero (hw _) (varBase_vPoint_nonzero _ _ _ _)
  · change occValue row w (r,j) * wireBase row (r,j) (vPoint r v j b) ≠ 0
    simp only [occValue,wireBase,he,wireBaseAt_vPoint]
    exact mul_ne_zero (hw _) (varBase_vPoint_nonzero _ _ _ _)
  · intro z
    simpa only [wireBase,he] using rowProbe_Q_identity r v j b z
  · simp only [wireBase,he,wireBaseAt_vPoint]

#print axioms rowTensor_rPoint
#print axioms wireBaseAt_rPoint
#print axioms wireBaseAt_vPoint
#print axioms concrete_probe
end Q4
