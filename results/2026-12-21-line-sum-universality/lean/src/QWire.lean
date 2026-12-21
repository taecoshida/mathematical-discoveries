import QConcreteDefs
import QRouting
import QGateBox

namespace Q4

variable {R V : ℕ}

theorem sigma_sq (b : Bool) : sigma b * sigma b = 1 := by cases b <;> decide
theorem sigma_ne (b : Bool) : sigma b ≠ 0 := by cases b <;> decide

theorem rmeet_sign_ne (r : Fin R) (v : Fin V) (j : Fin 4) :
    (rowAddr r (rmeet r v j) : ℤ) ≠ 0 :=
  box_ne_zero_iff.mpr (rmeet_r r v j)

theorem vmeet_sign_ne (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool) :
    (varAddr v (vmeet r v j b) : ℤ) ≠ 0 :=
  box_ne_zero_iff.mpr (vmeet_v r v j b)

theorem wireSign_ne (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool) :
    wireSign r v j b ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (sigma_ne b)) (rmeet_sign_ne r v j)

theorem wireSign_sq (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool) :
    wireSign r v j b * wireSign r v j b = 1 := by
  have h := box_mul_box (rmeet_sign_ne r v j)
  unfold wireSign
  change (-(sigma b) * rowAddr r (rmeet r v j)) *
    (-(sigma b) * rowAddr r (rmeet r v j)) = 1
  calc
    _ = (sigma b * sigma b) * (rowAddr r (rmeet r v j) * rowAddr r (rmeet r v j)) := by ring
    _ = 1 := by rw [sigma_sq, show rowAddr r (rmeet r v j) * rowAddr r (rmeet r v j) = (1:ℤ) from h, mul_one]

theorem wireSign_abs (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool) :
    |wireSign r v j b| = 1 := by
  have h := wireSign_sq r v j b
  have h' : wireSign r v j b ^ 2 = 1 := by simpa only [pow_two] using h
  rcases sq_eq_one_iff.mp h' with h''|h'' <;> simp [h'']

theorem route_match (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool) :
    wireSign r v j b * coreP j (qprobe j) =
    coreQ (qprobe j) * varAddr v (vmeet r v j (route r v j b)) := by
  let l : ℤ := wireSign r v j b * coreP j (qprobe j)
  let t : ℤ := coreQ (qprobe j) * varAddr v (vmeet r v j false)
  have hp : (coreP j (qprobe j) : ℤ) * coreP j (qprobe j) = 1 :=
    box_mul_box (pbox_qprobe_ne (R:=ℤ) j)
  have hq : (coreQ (qprobe j) : ℤ) * coreQ (qprobe j) = 1 :=
    box_mul_box (qbox_qprobe_ne (R:=ℤ) j)
  have hv : (varAddr v (vmeet r v j false) : ℤ) * varAddr v (vmeet r v j false) = 1 :=
    box_mul_box (vmeet_sign_ne r v j false)
  have hl : l ^ 2 = 1 := by
    calc
      l^2 = (wireSign r v j b * wireSign r v j b) * (coreP j (qprobe j) * coreP j (qprobe j)) := by dsimp [l]; ring
      _ = 1 := by rw [wireSign_sq, hp, mul_one]
  have ht : t ^ 2 = 1 := by
    calc
      t^2 = (coreQ (qprobe j) * coreQ (qprobe j)) * (varAddr v (vmeet r v j false) * varAddr v (vmeet r v j false)) := by dsimp [t]; ring
      _ = 1 := by rw [hq,hv,mul_one]
  by_cases h : l = t
  · have hr : route r v j b = false := by unfold route; exact ite_eq_left h
    rw [hr]
    exact h
  · have hr : route r v j b = true := by unfold route; exact ite_eq_right h
    have hneg : l = -t := by
      rcases sq_eq_one_iff.mp hl with hl'|hl' <;> rcases sq_eq_one_iff.mp ht with ht'|ht' <;> omega
    rw [hr]
    change l = coreQ (qprobe j) * box (vlo v) (vhi v) (vmeet r v j true)
    rw [vmeet_flip,mul_neg]
    exact hneg

theorem row_addr_identity (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool)
    (x : Grid (Addr R V)) (hr : (rowAddr r x : ℤ) ≠ 0) (hh : (wireAddr r v j b x : ℤ) ≠ 0) :
    (rowAddr r x : ℤ) = rowAddr r (rmeet r v j) * wireAddr r v j b x := by
  have hs := hr_sign (A:=ℤ) (box_ne_zero_iff.mp hh) (box_ne_zero_iff.mp hr)
  have hm := box_mul_box hh
  calc
    _ = rowAddr r x * (wireAddr r v j b x * wireAddr r v j b x) := by
      rw [show wireAddr r v j b x * wireAddr r v j b x = (1:ℤ) from hm,mul_one]
    _ = _ := by
      rw [← mul_assoc]
      exact congrArg (fun z : ℤ => z * wireAddr r v j b x) hs

theorem var_addr_identity (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool)
    (x : Grid (Addr R V)) (hr : (varAddr v x : ℤ) ≠ 0) (hh : (wireAddr r v j b x : ℤ) ≠ 0) :
    (varAddr v x : ℤ) = varAddr v (vmeet r v j b) * wireAddr r v j b x := by
  have hs := hv_sign (A:=ℤ) (box_ne_zero_iff.mp hh) (box_ne_zero_iff.mp hr)
  have hm := box_mul_box hh
  calc
    _ = varAddr v x * (wireAddr r v j b x * wireAddr r v j b x) := by
      rw [show wireAddr r v j b x * wireAddr r v j b x = (1:ℤ) from hm,mul_one]
    _ = _ := by
      rw [← mul_assoc]
      exact congrArg (fun z : ℤ => z * wireAddr r v j b x) hs

theorem row_overlap_identity (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool)
    (z : Fin 4 → ℤ) (x : Grid (CAxes R V))
    (hr : rowTensor r z x ≠ 0) (hh : (wireBaseAt r v j b x : ℤ) ≠ 0) :
    rowTensor r z x = sigma b * z j * wireBaseAt r v j b x := by
  have hr' : gate z (left x) * rowAddr r (right x) ≠ 0 := hr
  have hh' : wireSign r v j b * (coreP j (left x) * wireAddr r v j (route r v j b) (right x)) ≠ 0 := by exact hh
  have hp : (coreP j (left x) : ℤ) ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh').2).1
  have ha := row_addr_identity r v j (route r v j b) (right x) (mul_ne_zero_iff.mp hr').2 (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh').2).2
  have hg := pbox_gate_identity z j (left x) hp (mul_ne_zero_iff.mp hr').1
  change gate z (left x) = -z j * coreP j (left x) at hg
  change gate z (left x) * rowAddr r (right x) = sigma b * z j * (wireSign r v j b * (coreP j (left x) * wireAddr r v j (route r v j b) (right x)))
  rw [ha,hg]
  unfold wireSign
  calc
    _ = (-z j) * coreP j (left x) * (rowAddr r (rmeet r v j) * wireAddr r v j (route r v j b) (right x)) := rfl
    _ = (sigma b * sigma b) * ((-z j) * coreP j (left x) * (rowAddr r (rmeet r v j) * wireAddr r v j (route r v j b) (right x))) := by rw [sigma_sq,one_mul]
    _ = _ := by ring

theorem var_overlap_identity (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool)
    (x : Grid (CAxes R V)) (hv : (varBase v x : ℤ) ≠ 0) (hh : (wireBaseAt r v j b x : ℤ) ≠ 0) :
    (varBase v x : ℤ) = wireBaseAt r v j b x := by
  have hv' : (coreQ (left x) : ℤ) * varAddr v (right x) ≠ 0 := hv
  have hh' : wireSign r v j b * (coreP j (left x) * wireAddr r v j (route r v j b) (right x)) ≠ 0 := by exact hh
  have hp : (coreP j (left x) : ℤ) ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh').2).1
  have hq := (pbox_qbox_overlap (R:=ℤ) j (left x)).mp ⟨hp,(mul_ne_zero_iff.mp hv').1⟩
  have ha := var_addr_identity r v j (route r v j b) (right x) (mul_ne_zero_iff.mp hv').2 (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh').2).2
  change (coreQ (left x) : ℤ) * varAddr v (right x) = wireSign r v j b * (coreP j (left x) * wireAddr r v j (route r v j b) (right x))
  rw [hq,ha,←mul_assoc,← route_match]
  ring

#print axioms sigma_sq
#print axioms wireSign_ne
#print axioms wireSign_sq
#print axioms wireSign_abs
#print axioms route_match
#print axioms row_addr_identity
#print axioms var_addr_identity
#print axioms row_overlap_identity
#print axioms var_overlap_identity

end Q4
