import D14SmithMatrix
import Mathlib.Algebra.FreeAbelianGroup.Finsupp

/-! Comparison with ordinary integer vectors modulo the integer row span. -/
noncomputable section
namespace GQ.Pres
open FreeAddCommGroup
variable {I V : Type}

def coords (V : Type) [Finite V] : FreeAddCommGroup V ≃+ (V → ℤ) where
  toEquiv := (equivFinsupp V).toEquiv.trans Finsupp.equivFunOnFinite
  map_add' x y := by
    change (toFinsupp (x + y) : V → ℤ) = (toFinsupp x : V → ℤ) + (toFinsupp y : V → ℤ)
    rw [map_add]
    rfl

@[simp] theorem coords_of [Finite V] [DecidableEq V] (v w : V) :
    coords V (of v) w = if w = v then 1 else 0 := by
  change toFinsupp (of v) w = _
  rw [toFinsupp_of,Finsupp.single_apply]

abbrev RowQuotient (a : I → V → ℤ) :=
  (V → ℤ) ⧸ (Submodule.span ℤ (Set.range a)).toAddSubgroup

def toSpan [Finite V] (A : I → FreeAddCommGroup V) (a : I → V → ℤ)
    (ha : ∀ i, coords V (A i) = a i) : Presented A ≃+ RowQuotient a :=
  QuotientAddGroup.congr _ _ (coords V) (by
    rw [relations,AddMonoidHom.map_closure,← Set.range_comp,Submodule.span_int_eq_addSubgroupClosure]
    have he : ((coords V : FreeAddCommGroup V →+ (V → ℤ)) ∘ A) = a := funext ha
    rw [he])

def unitClass [DecidableEq V] (a : I → V → ℤ) (v : V) : RowQuotient a :=
  QuotientAddGroup.mk' _ (fun w => if w = v then 1 else 0)

theorem toSpan_gen [Finite V] [DecidableEq V] (A : I → FreeAddCommGroup V) (a : I → V → ℤ)
    (ha : ∀ i, coords V (A i) = a i) (v : V) :
    toSpan A a ha (gen A v) = unitClass a v := by
  change QuotientAddGroup.mk' _ (coords V (of v)) = _
  unfold unitClass
  exact congrArg (QuotientAddGroup.mk' _) (funext (coords_of v))

theorem coords_matrix [Fintype V] (a : I → V → ℤ) (i : I) :
    coords V (matrixRel a i) = a i := by
  classical
  funext w
  simp [matrixRel,map_sum,Finset.sum_apply]

def matrixToSpan [Fintype V] (a : I → V → ℤ) :
    Presented (matrixRel a) ≃+ RowQuotient a :=
  toSpan _ _ (coords_matrix a)

variable {q : ℕ} {J : Type} [Fintype J] [DecidableEq J] (m : Grid q J → ℤ)

/-- Incidence of a selected cell with an axis line, indexed by axis and basepoint.
Repeated copies of a line give the same row. -/
def incidence (p : J × Grid q J) (c : Cell m) : ℤ :=
  if c.val = Function.update p.2 p.1 (c.val p.1) then 1 else 0

theorem coords_mask (p : J × Grid q J) :
    coords (Cell m) (maskRel m p) = incidence m p := by
  funext c
  have h (x : Grid q J) :
      coords (Cell m) (extendZero m of x) c = if c.val = x then 1 else 0 := by
    by_cases hx : m x = 0
    · have hne : c.val ≠ x := fun e => c.property (e.symm ▸ hx)
      simp [extendZero,hx,hne]
    · simp [extendZero,hx,Subtype.ext_iff]
  rw [maskRel,map_sum,Finset.sum_apply]
  simp_rw [h]
  apply Finset.sum_eq_single (c.val p.1) _ _ |>.trans
  · rfl
  · intro t _ ht
    exact ite_eq_right fun e => ht (by simpa using congrFun e.symm p.1)
  · simp

def maskToSpan : Presented (maskRel m) ≃+ RowQuotient (incidence m) :=
  toSpan _ _ (coords_mask m)

#print axioms matrixToSpan
#print axioms maskToSpan
end GQ.Pres

namespace GQ
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

/-- Both sides are quotients of ordinary integer vectors by the integer span
of the displayed rows. The target rows are the 0–1 incidences of axis lines. -/
theorem matrix_row_span {q R V : ℕ} (hq : 4 ≤ q) (a : Fin R → Fin V → ℤ) (b : ℕ)
    (hb : ∀ i j, (a i j).natAbs < 2^b) :
    ∃ (D : ℕ) (m : Grid q (Fin D) → ℤ) (read : Fin V → Pres.Cell m),
      D ≤ UDim q (1 + R * (1 + V * (2*b + 2))) (1 + V + R * (V * (2*b + 2))) ∧
      Function.Injective read ∧
      ∃ e : Pres.RowQuotient a ≃+ Pres.RowQuotient (Pres.incidence m),
        ∀ j, e (Pres.unitClass a j) = Pres.unitClass (Pres.incidence m) (read j) := by
  obtain ⟨D,m,read,hd,hi,f,hf⟩ := matrix_presentation hq a b hb
  refine ⟨D,m,read,hd,hi,((Pres.matrixToSpan a).symm.trans f).trans (Pres.maskToSpan m),?_⟩
  intro j
  have h : (Pres.matrixToSpan a).symm (Pres.unitClass a j) = Pres.gen _ j :=
    (Pres.matrixToSpan a).symm_apply_eq.mpr (Pres.toSpan_gen _ _ (Pres.coords_matrix a) j).symm
  simp only [AddEquiv.trans_apply,h,hf]
  exact Pres.toSpan_gen _ _ (Pres.coords_mask m) _

#print axioms matrix_row_span
end GQ
