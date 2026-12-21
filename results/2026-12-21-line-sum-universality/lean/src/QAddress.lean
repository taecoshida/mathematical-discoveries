import QCore
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Card

namespace Q4
def binaryDigit (b : Bool) : Fin 2 := ⟨b.toNat, b.toNat_lt⟩

def dataBits (N : ℕ) : Fin N ↪ (Fin (Nat.clog 2 N) → Fin 2) where
  toFun x i := binaryDigit (x.val.testBit i.val)
  inj' := by
    intro x y h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < Nat.clog 2 N
    · have hb : Function.Injective binaryDigit := by decide
      exact hb (congrFun h ⟨i, hi⟩)
    · have hp : N ≤ 2^i := (Nat.le_pow_clog (by decide : 1 < 2) N).trans
        (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi))
      rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hp),
          Nat.testBit_lt_two_pow (y.isLt.trans_le hp)]

def parityWord {m : ℕ} (w : Fin m → Fin 2) : Option (Fin m) → Fin 2
  | none => - ∑ i, w i
  | some i => w i

theorem parityWord_sum {m : ℕ} (w : Fin m → Fin 2) : ∑ i, parityWord w i = 0 := by
  rw [Fintype.sum_option]
  exact neg_add_cancel _

theorem parityWord_two {m : ℕ} {u v : Fin m → Fin 2} (h : u ≠ v) :
    ∃ i j, i ≠ j ∧ parityWord u i ≠ parityWord v i ∧ parityWord u j ≠ parityWord v j := by
  have h₁ : ∃ i, u i ≠ v i := by
    by_contra! hh
    exact h (funext hh)
  obtain ⟨k,hk⟩ := h₁
  refine ⟨some k, ?_⟩
  by_contra h₂
  have he : ∑ i ∈ Finset.univ.erase (some k), parityWord u i =
      ∑ i ∈ Finset.univ.erase (some k), parityWord v i := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    by_contra hn
    exact h₂ ⟨i, (Finset.mem_erase.mp hi).1.symm, hk, hn⟩
  have hu := Finset.sum_erase_add Finset.univ (parityWord u) (Finset.mem_univ (some k))
  have hv := Finset.sum_erase_add Finset.univ (parityWord v) (Finset.mem_univ (some k))
  rw [parityWord_sum, he] at hu
  rw [parityWord_sum] at hv
  exact hk (add_left_cancel (hu.trans hv.symm))

def bitBool (b : Fin 2) : Bool := decide (b = 1)

def code (N : ℕ) (x : Fin N) (i : Fin (Nat.clog 2 N + 1)) : Bool :=
  bitBool (parityWord (dataBits N x) (finSuccEquiv _ i))

theorem code_separates {N : ℕ} {x y : Fin N} (h : x ≠ y) :
    ∃ i j, i ≠ j ∧ code N x i ≠ code N y i ∧ code N x j ≠ code N y j := by
  have hb : Function.Injective bitBool := by decide
  obtain ⟨i,j,hij,hi,hj⟩ := parityWord_two ((dataBits N).injective.ne h)
  let e := finSuccEquiv (Nat.clog 2 N)
  refine ⟨e.symm i, e.symm j, e.symm.injective.ne hij, ?_, ?_⟩
  · simpa only [code, e, Equiv.apply_symm_apply] using hb.ne hi
  · simpa only [code, e, Equiv.apply_symm_apply] using hb.ne hj

theorem address_dimension (R V : ℕ) :
    3 + (Nat.clog 2 R + 1) + (Nat.clog 2 V + 1) + (Nat.clog 2 4 + 1) + 2 + 1 =
    11 + Nat.clog 2 R + Nat.clog 2 V := by
  have h : Nat.clog 2 4 = 2 := by decide
  omega
end Q4
