import QConcreteDefs
import QGlue
import QGateBox
import Mathlib.Algebra.Order.Ring.Abs

namespace Q4
open GlueData

variable {R V : ℕ}

noncomputable def concreteData (row : RowMap R V) (w : Fin V → ℤ) :
    GlueData (CAxes R V) row w := ⟨rowRef row w,rowTensor,varBase,wireBase row⟩

theorem cdata_Fcomp (row : RowMap R V) (w : Fin V → ℤ) (k : Fin R ⊕ Fin V) :
    (concreteData row w).Fcomp k = fComp row w k := by
  cases k <;> rfl

theorem cdata_Hcomp (row : RowMap R V) (w : Fin V → ℤ) (e : Fin R × Fin 4) :
    (concreteData row w).Hcomp e = hComp row w e := by
  funext x
  cases he : row e.1 e.2 with
  | none => simp [GlueData.Hcomp,concreteData,hComp,occValue,he]
  | some p => obtain ⟨v,b⟩ := p; simp [GlueData.Hcomp,concreteData,hComp,occValue,he]

theorem lines_const_mul {I A : Type*} [DecidableEq I] [CommRing A] (c : A)
    {f : Grid I → A} (h : Lines f) : Lines (fun x => c * f x) := by
  intro j x
  simp only [← mul_add,h j x,mul_zero]

theorem rowTensor_lines {S : Type*} [CommRing S] (r : Fin R) (z : Fin 4 → S)
    (hz : z 0 + z 1 + z 2 + z 3 = 0) : Lines (rowTensor (V := V) r z) :=
  tensor_lines (gate_lines z hz) (box_lines _ _ (r_ne r))

theorem varBase_lines {S : Type*} [CommRing S] (v : Fin V) :
    Lines (varBase (R := R) (S := S) v) :=
  tensor_lines qbox_lines (box_lines _ _ (v_ne v))

theorem wireBaseAt_lines {S : Type*} [CommRing S] (r : Fin R) (v : Fin V)
    (j : Fin 4) (b : Bool) : Lines (wireBaseAt (S := S) r v j b) :=
  lines_const_mul _ (tensor_lines (pbox_lines j) (box_lines _ _ (h_ne r v j _)))

theorem wireBase_lines {S : Type*} [CommRing S] (row : RowMap R V) (e : Fin R × Fin 4) :
    Lines (wireBase (S := S) row e) := by
  rcases e with ⟨r,j⟩
  cases he : row r j with
  | none => intro i x; simp [wireBase,he]
  | some p =>
    obtain ⟨v,b⟩ := p
    simpa only [wireBase,he] using wireBaseAt_lines (S:=S) r v j b

theorem concrete_F_lines (row : RowMap R V) (w : Fin V → ℤ) (hl : RowLaws row w) :
    ∀ k, Lines ((concreteData row w).Fcomp k) := by
  intro k
  cases k with
  | inl r => exact rowTensor_lines r _ (hl r)
  | inr v => exact lines_const_mul _ (varBase_lines v)

theorem concrete_H_lines (row : RowMap R V) (w : Fin V → ℤ) :
    ∀ e, Lines ((concreteData row w).Hcomp e) := by
  intro e
  exact lines_const_mul _ (wireBase_lines row e)

theorem mul_mag_one (x y : ℤ) (hy : y = 0 ∨ |y| = 1) :
    x*y = 0 ∨ |x*y| = |x| := by
  rcases hy with rfl | h
  · simp
  · right; rw [abs_mul,h,mul_one]

theorem rowAddr_rmeet_ne_local (r : Fin R) (v : Fin V) (j : Fin 4) :
    (rowAddr r (rmeet r v j) : ℤ) ≠ 0 := by
  intro hz
  obtain ⟨i,h₁,h₂⟩ := box_zero.mp hz
  exact (rmeet_r r v j i).elim h₁ h₂

theorem wireSign_abs_local (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool) :
    |wireSign r v j b| = 1 := by
  have h := (box_abs (rlo r) (rhi r) (rmeet r v j)).resolve_left (rowAddr_rmeet_ne_local r v j)
  change |rowAddr r (rmeet r v j)| = 1 at h
  cases b <;> simp [wireSign,sigma,h]

theorem wireSign_ne_local (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool) :
    wireSign r v j b ≠ 0 := by
  intro h
  have hz := wireSign_abs_local r v j b
  rw [h,abs_zero] at hz
  exact zero_ne_one hz

theorem varBase_abs (v : Fin V) (x : Grid (CAxes R V)) :
    varBase (S:=ℤ) v x = 0 ∨ |varBase (S:=ℤ) v x| = 1 := by
  have hq : coreQ (S:=ℤ) (left x) = 0 ∨ |coreQ (S:=ℤ) (left x)| = 1 := qbox_abs _
  have hb := box_abs (vlo (R:=R) v) (vhi v) (right x)
  rcases hq with hq|hq
  · simp [varBase,tensor,hq]
  · rcases hb with hb|hb
    · simp [varBase,tensor,varAddr,hb]
    · right
      simp [varBase,tensor,varAddr,abs_mul,hq,hb]

theorem wireBaseAt_abs (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool)
    (x : Grid (CAxes R V)) :
    wireBaseAt (S:=ℤ) r v j b x = 0 ∨ |wireBaseAt (S:=ℤ) r v j b x| = 1 := by
  have hp : coreP (S:=ℤ) j (left x) = 0 ∨ |coreP (S:=ℤ) j (left x)| = 1 := pbox_abs _ _
  have hb := box_abs (hlo r v j) (hhi r v j (route r v j b)) (right x)
  rcases hp with hp|hp
  · simp [wireBaseAt,tensor,hp]
  · rcases hb with hb|hb
    · simp [wireBaseAt,tensor,wireAddr,hb]
    · right
      simp [wireBaseAt,tensor,wireAddr,abs_mul,wireSign_abs_local,hp,hb]

theorem concrete_F_values (row : RowMap R V) (w : Fin V → ℤ) :
    ∀ k x, (concreteData row w).Fcomp k x = 0 ∨
      ∃ v, |(concreteData row w).Fcomp k x| = |w v| := by
  intro k x
  cases k with
  | inr v =>
    change w v * varBase v x = 0 ∨ ∃ v', |w v * varBase v x| = |w v'|
    rcases mul_mag_one (w v) _ (varBase_abs v x) with h|h
    · exact Or.inl h
    · exact Or.inr ⟨v,h⟩
  | inl r =>
    let a := rowEval (row r) w
    change gate a (left x) * rowAddr r (right x) = 0 ∨
      ∃ v, |gate a (left x) * rowAddr r (right x)| = |w v|
    have hs := mul_mag_one (gate a (left x)) _ (box_abs (rlo r) (rhi r) (right x))
    rcases hs with hs|hs
    · exact Or.inl hs
    · rcases (gate_magnitudes a).1 (left x) with hg|⟨j,hj⟩
      · left; rw [hg,zero_mul]
      · cases he : row r j with
        | none =>
          have h0 : a j = 0 := by simp [a,rowEval,he]
          left; rw [← abs_eq_zero]
          change |gate a (left x) * box (rlo r) (rhi r) (right x)| = 0
          rw [hs,hj,h0,abs_zero]
        | some p =>
          obtain ⟨v,b⟩ := p
          right; refine ⟨v, ?_⟩
          change |gate a (left x) * box (rlo r) (rhi r) (right x)| = |w v|
          rw [hs,hj]
          cases b <;> simp [a,rowEval,he]

theorem concrete_H_values (row : RowMap R V) (w : Fin V → ℤ) :
    ∀ e x, (concreteData row w).Hcomp e x = 0 ∨
      ∃ v, |(concreteData row w).Hcomp e x| = |w v| := by
  rintro ⟨r,j⟩ x
  cases he : row r j with
  | none => left; simp [GlueData.Hcomp,concreteData,he]
  | some p =>
    obtain ⟨v,b⟩ := p
    have h : (concreteData row w).Hcomp (r,j) x =
        w v * wireBaseAt r v j b x := by simp [GlueData.Hcomp,concreteData,wireBase,he]
    rw [h]
    rcases mul_mag_one (w v) _ (wireBaseAt_abs r v j b x) with h|h
    · exact Or.inl h
    · exact Or.inr ⟨v,h⟩

theorem concrete_attain (row : RowMap R V) (w : Fin V → ℤ) :
    ∀ v, ∃ k x, |(concreteData row w).Fcomp k x| = |w v| := by
  intro v
  refine ⟨Sum.inr v,join qlo (vlo v),?_⟩
  change |w v * varBase v (join qlo (vlo v))| = |w v|
  simp [varBase,coreQ,varAddr]

theorem rowTensor_span (r : Fin R) (u : Fin 4 → ℤ)
    (g : Grid (CAxes R V) → ℚ) (hl : Lines g) (hs : Supported (rowTensor r u) g) :
    ∃ z : Fin 4 → ℚ, Supported u z ∧ z 0 + z 1 + z 2 + z 3 = 0 ∧
      ∀ x, g x = rowTensor r z x := by
  obtain ⟨a,ha,haS,he⟩ := tensor_span (gate u) (rlo r) (rhi r) (r_ne r) g hl hs
  obtain ⟨z,hsum,hz,he'⟩ := gate_span u a ha haS
  refine ⟨z,hz,hsum,?_⟩
  intro x
  rw [he,he']
  rfl

theorem concrete_row_span (row : RowMap R V) (w : Fin V → ℤ)
    (r : Fin R) (g : Grid (CAxes R V) → ℚ) (hl : Lines g)
    (hs : Supported ((concreteData row w).rowI r) g) :
    ∃ z : Fin 4 → ℚ, Supported (rowEval (row r) w) z ∧
      z 0 + z 1 + z 2 + z 3 = 0 ∧ ∀ x, g x = (concreteData row w).rowQ r z x :=
  rowTensor_span r _ g hl hs

theorem varBase_span_aux (v : Fin V) (g : Grid (CAxes R V) → ℚ)
    (hl : Lines g) (hs : Supported (varBase (S := ℤ) v) g) :
    ∃ y : ℚ, ∀ x, g x = y * (varBase v x : ℚ) := by
  obtain ⟨a,ha,haS,he⟩ := tensor_span (coreQ (S:=ℤ)) (vlo v) (vhi v) (v_ne v) g hl hs
  refine ⟨a qlo,?_⟩
  intro x
  rw [he]
  change a (left x) * varAddr v (right x) = a qlo * (coreQ (left x) * varAddr v (right x))
  rw [qbox_span a ha haS]
  change a qlo * coreQ (left x) * varAddr v (right x) = _
  rw [mul_assoc]

theorem concrete_var_span (row : RowMap R V) (w : Fin V → ℤ)
    (v : Fin V) (g : Grid (CAxes R V) → ℚ) (hl : Lines g)
    (hs : Supported ((concreteData row w).varB v) g) :
    ∃ y : ℚ, ∀ x, g x = y * ((concreteData row w).varB v x : ℚ) := by
  obtain ⟨y,hy⟩ := varBase_span_aux v g hl hs
  refine ⟨y,?_⟩
  intro x
  rw [hy]
  change y * (varBase (S:=ℚ) v x) = y * ((varBase (S:=ℤ) v x : ℤ) : ℚ)
  simp only [varBase,tensor,coreQ,varAddr,Int.cast_mul,box_cast]

theorem wireBase_span_aux (row : RowMap R V) (e : Fin R × Fin 4)
    (g : Grid (CAxes R V) → ℚ) (hl : Lines g)
    (hs : Supported (wireBase (S:=ℤ) row e) g) :
    ∃ t : ℚ, ∀ x, g x = t * (wireBase row e x : ℚ) := by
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
    obtain ⟨a,ha,haS,heg⟩ := tensor_span (coreP (S:=ℤ) j) _ _ (h_ne r v j _) g hl ht
    refine ⟨a (probe j) / (wireSign r v j b : ℚ),?_⟩
    intro x
    rw [heg]
    have hn : (wireSign r v j b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (wireSign_ne_local r v j b)
    change a (left x) * wireAddr r v j (route r v j b) (right x) =
      a (probe j) / (wireSign r v j b : ℚ) * wireBase row (r,j) x
    rw [pbox_span j a ha haS]
    simp only [wireBase,he,wireBaseAt,tensor]
    change a (probe j) * coreP j (left x) * wireAddr r v j (route r v j b) (right x) =
      a (probe j) / (wireSign r v j b : ℚ) *
        ((wireSign r v j b : ℚ) * (coreP j (left x) * wireAddr r v j (route r v j b) (right x)))
    rw [← mul_assoc (a (probe j) / _) _, div_mul_cancel₀ _ hn, mul_assoc]

theorem concrete_wire_span (row : RowMap R V) (w : Fin V → ℤ)
    (e : Fin R × Fin 4) (g : Grid (CAxes R V) → ℚ) (hl : Lines g)
    (hs : Supported ((concreteData row w).wireB e) g) :
    ∃ t : ℚ, ∀ x, g x = t * ((concreteData row w).wireB e x : ℚ) := by
  obtain ⟨t,ht⟩ := wireBase_span_aux row e g hl hs
  refine ⟨t,?_⟩
  intro x
  rw [ht]
  change t * (wireBase (S:=ℚ) row e x) = t * ((wireBase (S:=ℤ) row e x : ℤ) : ℚ)
  rcases e with ⟨r,j⟩
  cases he : row r j with
  | none => simp [wireBase,he]
  | some p =>
    obtain ⟨v,b⟩ := p
    simp [wireBase,he,wireBaseAt,tensor,coreP,wireAddr,box_cast]

theorem concrete_scale (row : RowMap R V) (w : Fin V → ℤ)
    (r : Fin R) (k : ℚ) (x : Grid (CAxes R V)) :
    (concreteData row w).rowQ r (fun j => k * ((rowEval (row r) w j : ℤ) : ℚ)) x =
      k * ((concreteData row w).rowI r x : ℚ) := by
  simp only [concreteData,rowTensor,rowRef,tensor,gate_scale,rowAddr,Int.cast_mul,box_cast,mul_assoc]

#print axioms concrete_F_lines
#print axioms concrete_H_lines
#print axioms concrete_F_values
#print axioms concrete_H_values
#print axioms concrete_attain
#print axioms concrete_row_span
#print axioms concrete_var_span
#print axioms concrete_wire_span
#print axioms concrete_scale

end Q4
