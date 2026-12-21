import GUniversal
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Pi

namespace GQ
set_option synthInstance.maxSize 1024
variable {q R V : ℕ} (hq : 4 ≤ q) (T : FullTile q) (row : Fin R → Fin q → Option (Fin V × Bool))

def RowSubmodule (S : Type) [CommRing S] : Submodule S (Fin V → S) where
  carrier := {y | RowLaws row y}
  zero_mem' := by
    intro i
    apply Finset.sum_eq_zero
    intro j _
    rcases h : row i j with _|⟨v,b⟩ <;> simp [rowEval,h]
  add_mem' := by
    intro y z hy hz i
    have he (j : Fin q) : rowEval (row i) (y+z) j = rowEval (row i) y j + rowEval (row i) z j := by
      rcases h : row i j with _|⟨v,b⟩
      · simp [rowEval,h]
      · cases b <;> simp [rowEval,h,add_comm]
    simp only [he,Finset.sum_add_distrib,hy i,hz i,add_zero]
  smul_mem' := by
    intro a y hy i
    have he (j : Fin q) : rowEval (row i) (a • y) j = a * rowEval (row i) y j := by
      rcases h : row i j with _|⟨v,b⟩
      · simp [rowEval,h]
      · cases b <;> simp [rowEval,h]
    simp only [he,← Finset.mul_sum,hy i,mul_zero]

def MaskSubmodule {I : Type} [DecidableEq I] (M : Grid q I → ℤ) (S : Type) [CommRing S] :
    Submodule S (Grid q I → S) where
  carrier := {g | Lines g ∧ Q4.Supported M g}
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨fun j x => by simp only [Pi.add_apply,Finset.sum_add_distrib,hf.1 j x,hg.1 j x,add_zero],
      fun x hx => by simp only [Pi.add_apply,hf.2 x hx,hg.2 x hx,add_zero]⟩
  smul_mem' := by
    intro a f hf
    exact ⟨fun j x => by simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hf.1 j x,mul_zero],
      fun x hx => by simp only [Pi.smul_apply,hf.2 x hx,smul_zero]⟩

noncomputable def uLinearMap (S : Type) [CommRing S] :
    RowSubmodule row S →ₗ[S] MaskSubmodule (uMask hq T row) S where
  toFun y := ⟨uW hq T row y.val, u_lines hq T row _ y.property, u_supported hq T row _⟩
  map_add' y z := by
    apply Subtype.ext
    funext x
    change uW hq T row (fun v => y.val v + z.val v) x = uW hq T row y.val x + uW hq T row z.val x
    simpa only [one_mul] using u_linear hq T row 1 1 y.val z.val x
  map_smul' a y := by
    apply Subtype.ext
    funext x
    change uW hq T row (fun v => a * y.val v) x = a * uW hq T row y.val x
    simpa only [zero_mul,add_zero] using u_linear hq T row a 0 y.val y.val x

noncomputable def uRatLinearEquiv :
    RowSubmodule row ℚ ≃ₗ[ℚ] MaskSubmodule (uMask hq T row) ℚ where
  __ := uLinearMap hq T row ℚ
  invFun g := ⟨fun v => g.val (uRead (R:=R) hq T v), by
    obtain ⟨y,hy,he⟩ := u_inverse_rat hq T row g.val g.property.1 g.property.2
    simp only [he,u_probe]
    exact hy⟩
  left_inv y := by
    apply Subtype.ext
    funext v
    exact u_probe hq T row y.val v
  right_inv g := by
    apply Subtype.ext
    change uW hq T row (fun v => g.val (uRead (R:=R) hq T v)) = g.val
    obtain ⟨y,_,he⟩ := u_inverse_rat hq T row g.val g.property.1 g.property.2
    simp only [he,u_probe]

@[simp] theorem uRatLinearEquiv_apply (y : RowSubmodule row ℚ) :
    (uRatLinearEquiv hq T row y).val = uW hq T row y.val := rfl

@[simp] theorem uRatLinearEquiv_read (g : MaskSubmodule (uMask hq T row) ℚ) (v : Fin V) :
    ((uRatLinearEquiv hq T row).symm g).val v = g.val (uRead (R:=R) hq T v) := rfl

#print axioms uRatLinearEquiv

noncomputable def uIntLinearEquiv :
    RowSubmodule row ℤ ≃ₗ[ℤ] MaskSubmodule (uMask hq T row) ℤ where
  __ := uLinearMap hq T row ℤ
  invFun g := ⟨fun v => g.val (uRead (R:=R) hq T v), by
    obtain ⟨y,hy,he⟩ := u_inverse_int hq T row g.val g.property.1 g.property.2
    simp only [he,u_probe]
    exact hy⟩
  left_inv y := by
    apply Subtype.ext
    funext v
    exact u_probe hq T row y.val v
  right_inv g := by
    apply Subtype.ext
    change uW hq T row (fun v => g.val (uRead (R:=R) hq T v)) = g.val
    obtain ⟨y,_,he⟩ := u_inverse_int hq T row g.val g.property.1 g.property.2
    simp only [he,u_probe]

@[simp] theorem uIntLinearEquiv_apply (y : RowSubmodule row ℤ) :
    (uIntLinearEquiv hq T row y).val = uW hq T row y.val := rfl

@[simp] theorem uIntLinearEquiv_read (g : MaskSubmodule (uMask hq T row) ℤ) (v : Fin V) :
    ((uIntLinearEquiv hq T row).symm g).val v = g.val (uRead (R:=R) hq T v) := rfl

#print axioms uIntLinearEquiv
end GQ
