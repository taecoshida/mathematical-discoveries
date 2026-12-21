import GCore
namespace GQ

def rowEval {q : ℕ} {V R : Type*} [AddGroup R] (row : Fin q → Option (V × Bool))
    (w : V → R) (j : Fin q) : R :=
  match row j with
  | none => 0
  | some (v,b) => if b then w v else -w v

def RowLaws {q : ℕ} {A V R : Type*} [AddCommGroup R] (row : A → Fin q → Option (V × Bool))
    (w : V → R) : Prop := ∀ i, ∑ j, rowEval (row i) w j = 0

namespace Rec
abbrev r (q : ℕ) := (q-1)/2
variable {p q n : ℕ}

private noncomputable def widen {V : Type*} (q : ℕ) (f : Fin p → Option (V × Bool)) :
    Fin q → Option (V × Bool) :=
  if h : p ≤ q then Function.extend (Fin.castLE h) f (fun _ => none) else fun _ => none

private theorem sum_widen {V R : Type*} [AddCommGroup R] (h : p ≤ q)
    (f : Fin p → Option (V × Bool)) (z : V → R) :
    ∑ j, rowEval (widen q f) z j = ∑ j, rowEval f z j := by
  rw [widen,dite_eq_left h]
  symm
  refine Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ ?_ ?_
  · intro t ht
    rw [rowEval,Function.extend_apply' _ _ _ ht]
  · intro t
    simp only [rowEval, (Fin.castLE_injective h).extend_apply]

noncomputable def row (q n : ℕ) : Fin (n+1) → Fin q → Option (Fin (n+2) × Bool) :=
  Fin.cases
    (widen q (Fin.append (fun _ : Fin (r q+1) => some (0,true))
      (fun _ : Fin (r q) => some ((0 : Fin (n+1)).succ,false))))
    (fun i => widen q ![some (i.castSucc.succ,true), some (0,true),
      some (i.succ.succ,false), some (i.succ.succ,false)])

def w (q n : ℕ) : Fin (n+2) → ℤ :=
  Fin.cases ((r q : ℤ)*2^n) (fun i => (r q : ℤ)*2^n + 2^(n-i.val))

theorem r_pos (hq : 4 ≤ q) : 0 < (r q : ℤ) := by unfold r; omega

theorem base_eq {R : Type*} [CommRing R] (hq : 4 ≤ q) (z : Fin (n+2) → R) :
    ∑ j, rowEval (row q n 0) z j =
      ((r q : R)+1)*z 0 - (r q : R)*z (0 : Fin (n+1)).succ := by
  simp only [row,Fin.cases_zero]
  rw [sum_widen (show r q + 1 + r q ≤ q by unfold r; omega), Fin.sum_univ_add]
  simp [rowEval, nsmul_eq_mul,sub_eq_add_neg]

theorem step_eq {R : Type*} [CommRing R] (hq : 4 ≤ q) (z : Fin (n+2) → R) (i : Fin n) :
    ∑ j, rowEval (row q n i.succ) z j =
      z i.castSucc.succ + z 0 + -z i.succ.succ + -z i.succ.succ := by
  simp only [row,Fin.cases_succ]
  rw [sum_widen hq, Fin.sum_univ_four]
  rfl

theorem laws (hq : 4 ≤ q) (n : ℕ) : RowLaws (row q n) (w q n) := by
  intro a
  refine Fin.cases ?_ (fun i => ?_) a
  · rw [base_eq hq]
    simp only [w, Fin.cases_succ, Fin.cases_zero, Fin.val_zero, Nat.sub_zero]
    ring
  · rw [step_eq hq]
    have h : (2 : ℤ)^(n-i.val) = 2^(n-(i.val+1)) * 2 := by
      exact (congrArg (fun k : ℕ => (2 : ℤ)^k) (show n-i.val = n-(i.val+1)+1 by omega)).trans
        (pow_succ _ _)
    simp only [w, Fin.cases_succ, Fin.cases_zero, Fin.val_castSucc, Fin.val_succ, h]
    ring

theorem w_zero (q n : ℕ) : w q n 0 = (r q : ℤ)*2^n := by simp only [w, Fin.cases_zero]
theorem w_succ (q : ℕ) (i : Fin (n+1)) : w q n i.succ = (r q : ℤ)*2^n + 2^(n-i.val) := by
  simp only [w, Fin.cases_succ]

theorem ker (hq : 4 ≤ q) (z : Fin (n+2) → ℚ) (hz : RowLaws (row q n) z) :
    ∃ k : ℚ, ∀ i, z i = k * (w q n i : ℚ) := by
  let k := z 0 / (w q n 0 : ℚ)
  have hr : (r q : ℚ) ≠ 0 := by exact_mod_cast (r_pos hq).ne'
  have p : (w q n 0 : ℚ) ≠ 0 := by
    rw [w_zero,Int.cast_mul,Int.cast_natCast,Int.cast_pow]
    exact mul_ne_zero hr (pow_ne_zero _ (by norm_num))
  have eq0 : z 0 = k * (w q n 0 : ℚ) := (div_mul_cancel₀ _ p).symm
  refine ⟨k, fun j => Fin.cases eq0 (fun i => ?_) j⟩
  induction i using Fin.induction with
  | zero =>
    have h := hz 0
    have hw := laws hq n 0
    rw [base_eq hq] at h hw
    have hw' : ((r q : ℚ)+1)*w q n 0 - (r q : ℚ)*w q n (0 : Fin (n+1)).succ = 0 := by
      have hh := congrArg (fun x : ℤ => (x : ℚ)) hw
      push_cast at hh
      exact hh
    apply mul_left_cancel₀ hr
    rw [eq0] at h
    linarith only [h, congrArg (fun a => k * a) hw']
  | succ i ih =>
    have h := hz i.succ
    have hw := laws hq n i.succ
    rw [step_eq hq] at h hw
    have hw' : (w q n i.castSucc.succ : ℚ) + w q n 0 + -(w q n i.succ.succ : ℚ) +
        -(w q n i.succ.succ : ℚ) = 0 := by exact_mod_cast hw
    linarith only [eq0, ih, h, congrArg (fun a => k * a) hw']

theorem primitive (q n : ℕ) : Q4.Primitive (w q n) := by
  intro d hd
  have h := dvd_sub (hd (Fin.last n).succ) (hd 0)
  rw [w_succ, w_zero, Fin.val_last, Nat.sub_self, pow_zero, add_sub_cancel_left] at h
  exact isUnit_iff_dvd_one.mpr h

theorem bounds (q : ℕ) (i : Fin (n+2)) :
    (r q : ℤ)*2^n ≤ w q n i ∧ w q n i ≤ ((r q : ℤ)+1)*2^n := by
  have h : 0 < (2 : ℤ)^n := pow_pos (by decide) _
  rw [add_mul,one_mul]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [w_zero]
    omega
  · rw [w_succ]
    have lo : 0 < (2 : ℤ)^(n-j.val) := pow_pos (by decide) _
    have hi : (2 : ℤ)^(n-j.val) ≤ 2^n := pow_le_pow_right₀ (by decide) (Nat.sub_le _ _)
    omega

theorem positive (hq : 4 ≤ q) (i : Fin (n+2)) : 0 < w q n i :=
  lt_of_lt_of_le (mul_pos (r_pos hq) (pow_pos (by decide) _)) (bounds q i).1

theorem min_attained (hq : 4 ≤ q) (n : ℕ) : ∃ i, |w q n i| = (r q : ℤ)*2^n :=
  ⟨0, (abs_of_pos (positive hq _)).trans (w_zero q n)⟩

theorem max_attained (hq : 4 ≤ q) (n : ℕ) : ∃ i, |w q n i| = ((r q : ℤ)+1)*2^n := by
  refine ⟨(0 : Fin (n+1)).succ, ?_⟩
  rw [abs_of_pos (positive hq _), w_succ, Fin.val_zero, Nat.sub_zero]
  ring

theorem abs_bounds (hq : 4 ≤ q) (i : Fin (n+2)) :
    (r q : ℤ)*2^n ≤ |w q n i| ∧ |w q n i| ≤ ((r q : ℤ)+1)*2^n := by
  rw [abs_of_pos (positive hq _)]
  exact bounds q i

#print axioms laws
#print axioms ker
#print axioms primitive
#print axioms abs_bounds
#print axioms min_attained
#print axioms max_attained
end Rec
end GQ
