import D14SmithMask
import GLiftProd
import Mathlib.Algebra.BigOperators.Fin

namespace GQ
open scoped BigOperators
variable {q d : ℕ} {S : Type} [AddCommGroup S]

/-- The extra layer is determined from all the independent anchor layers. -/
def packTable (f : Fin q → Grid (q+1) (Fin d) → S) :
    Grid (q+1) (Fin (d+1)) → S :=
  fun x => Fin.lastCases (- ∑ t, f t (Fin.tail x)) (fun t => f t (Fin.tail x)) (x 0)

def packMask (M : Fin q → Grid (q+1) (Fin d) → ℤ) :
    Grid (q+1) (Fin (d+1)) → ℤ :=
  fun x => Fin.lastCases 1 (fun t => M t (Fin.tail x)) (x 0)

@[simp] theorem packTable_anchor (f : Fin q → Grid (q+1) (Fin d) → S)
    (t : Fin q) (x : Grid (q+1) (Fin d)) :
    packTable f (Fin.cons t.castSucc x) = f t x := by simp [packTable]

@[simp] theorem packTable_last (f : Fin q → Grid (q+1) (Fin d) → S)
    (x : Grid (q+1) (Fin d)) :
    packTable f (Fin.cons (Fin.last q) x) = - ∑ t, f t x := by simp [packTable]

@[simp] theorem packMask_anchor (M : Fin q → Grid (q+1) (Fin d) → ℤ)
    (t : Fin q) (x : Grid (q+1) (Fin d)) :
    packMask M (Fin.cons t.castSucc x) = M t x := by simp [packMask]

@[simp] theorem packMask_last (M : Fin q → Grid (q+1) (Fin d) → ℤ)
    (x : Grid (q+1) (Fin d)) :
    packMask M (Fin.cons (Fin.last q) x) = 1 := by simp [packMask]

theorem packTable_lines (f : Fin q → Grid (q+1) (Fin d) → S)
    (hf : ∀ t, Lines (f t)) : Lines (packTable f) := by
  intro i x
  obtain ⟨a,y,rfl⟩ : ∃ a y, Fin.cons a y = x := ⟨x 0,Fin.tail x,Fin.cons_self_tail x⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.update_cons_zero,Fin.sum_univ_castSucc,packTable_anchor,packTable_last,add_neg_cancel]
  · simp only [← Fin.cons_update]
    refine Fin.lastCases ?_ (fun t => ?_) a
    · simp only [packTable_last,Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_zero (fun t _ => hf t j y),neg_zero]
    · simpa only [packTable_anchor] using hf t j y

theorem packTable_supported (M : Fin q → Grid (q+1) (Fin d) → ℤ)
    (f : Fin q → Grid (q+1) (Fin d) → S) (hf : ∀ t, Q4.Supported (M t) (f t)) :
    Q4.Supported (packMask M) (packTable f) := by
  intro x hx
  obtain ⟨a,y,rfl⟩ : ∃ a y, Fin.cons a y = x := ⟨x 0,Fin.tail x,Fin.cons_self_tail x⟩
  revert hx
  refine Fin.lastCases ?_ (fun t => ?_) a
  · simp
  · simpa only [packMask_anchor,packTable_anchor] using hf t y

theorem packTable_inverse (M : Fin q → Grid (q+1) (Fin d) → ℤ)
    (g : Grid (q+1) (Fin (d+1)) → S)
    (hl : Lines g) (hs : Q4.Supported (packMask M) g) :
    let f := fun (t : Fin q) x => g (Fin.cons t.castSucc x)
    (∀ t, Lines (f t) ∧ Q4.Supported (M t) (f t)) ∧ g = packTable f := by
  dsimp
  constructor
  · intro t
    constructor
    · intro i x
      simpa only [← Fin.cons_update] using hl i.succ (Fin.cons t.castSucc x)
    · intro x hx
      exact hs _ (by simpa only [packMask_anchor] using hx)
  · funext x
    obtain ⟨a,y,rfl⟩ : ∃ a y, Fin.cons a y = x := ⟨x 0,Fin.tail x,Fin.cons_self_tail x⟩
    refine Fin.lastCases ?_ (fun t => ?_) a
    · have h := hl 0 (Fin.cons (Fin.last q) y)
      simp only [Fin.update_cons_zero,Fin.sum_univ_castSucc] at h
      rw [packTable_last]
      exact eq_neg_of_add_eq_zero_right h
    · simp

/-- One more axis packs q independent masked kernels for alphabet q+1;
the result works over every additive commutative group. -/
def packKernelEquiv (M : Fin q → Grid (q+1) (Fin d) → ℤ) (S : Type) [AddCommGroup S] :
    (∀ t, {f : Grid (q+1) (Fin d) → S // Lines f ∧ Q4.Supported (M t) f}) ≃
      {g : Grid (q+1) (Fin (d+1)) → S // Lines g ∧ Q4.Supported (packMask M) g} where
  toFun f := ⟨packTable (fun t => (f t).val),packTable_lines _ (fun t => (f t).property.1),
    packTable_supported M _ (fun t => (f t).property.2)⟩
  invFun g t := ⟨fun x => g.val (Fin.cons t.castSucc x),
    (packTable_inverse M g.val g.property.1 g.property.2).1 t⟩
  left_inv f := by funext t; apply Subtype.ext; funext x; simp
  right_inv g := Subtype.ext (packTable_inverse M g.val g.property.1 g.property.2).2.symm

#print axioms packKernelEquiv
end GQ
