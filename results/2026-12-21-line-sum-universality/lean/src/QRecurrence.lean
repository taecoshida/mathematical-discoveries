import QCoreAux
namespace Q4.Rec

def row (n : ℕ) (r : Fin (n+1)) : Fin 4 → Option (Fin (n+2) × Bool) :=
  Fin.cases
    (fun j => if j = 0 ∨ j = 1 then some (0,true)
      else if j = 2 then some ((0 : Fin (n+1)).succ,false) else none)
    (fun i j => if j = 0 then some (i.castSucc.succ,true)
      else if j = 1 then some (0,true) else some (i.succ.succ,false)) r

def w (n : ℕ) : Fin (n+2) → ℤ :=
  Fin.cases (2^n) (fun i => 2^n + 2^(n-i.val))

variable {n : ℕ}
theorem base_eq {R : Type*} [AddGroup R] (z : Fin (n+2) → R) :
    (rowEval (row n 0) z 0 + rowEval (row n 0) z 1 + rowEval (row n 0) z 2 +
      rowEval (row n 0) z 3) = z 0 + z 0 + -z (0 : Fin (n+1)).succ + 0 := by
  simp [rowEval, row]

theorem step_eq {R : Type*} [AddGroup R] (z : Fin (n+2) → R) (i : Fin n) :
    (rowEval (row n i.succ) z 0 + rowEval (row n i.succ) z 1 +
      rowEval (row n i.succ) z 2 + rowEval (row n i.succ) z 3) =
      z i.castSucc.succ + z 0 + -z i.succ.succ + -z i.succ.succ := by
  simp [rowEval, row]

theorem laws (n : ℕ) : RowLaws (row n) (w n) := by
  intro r
  refine Fin.cases ?_ (fun i => ?_) r
  · rw [base_eq]
    simp only [w, Fin.cases_succ, Fin.cases_zero, Fin.val_zero, Nat.sub_zero]
    ring
  · rw [step_eq]
    have h : (2 : ℤ)^(n-i.val) = 2^(n-(i.val+1)) * 2 := by
      exact (congrArg (fun k : ℕ => (2 : ℤ)^k) (show n-i.val = n-(i.val+1)+1 by omega)).trans
        (pow_succ _ _)
    simp only [w, Fin.cases_succ, Fin.cases_zero, Fin.val_castSucc, Fin.val_succ, h]
    ring

theorem w_zero (n : ℕ) : w n 0 = 2^n := by simp only [w, Fin.cases_zero]
theorem w_succ (i : Fin (n+1)) : w n i.succ = 2^n + 2^(n-i.val) := by
  simp only [w, Fin.cases_succ]

theorem ker (z : Fin (n+2) → ℚ) (hz : RowLaws (row n) z) :
    ∃ k : ℚ, ∀ i, z i = k * (w n i : ℚ) := by
  let k := z 0 / (w n 0 : ℚ)
  have p : (w n 0 : ℚ) ≠ 0 := by rw [w_zero]; norm_num
  have eq0 : z 0 = k * (w n 0 : ℚ) := (div_mul_cancel₀ _ p).symm
  refine ⟨k, fun j => Fin.cases eq0 (fun i => ?_) j⟩
  induction i using Fin.induction with
  | zero =>
    have h := hz 0
    have hw := laws n 0
    rw [base_eq] at h hw
    have hw' : (w n 0 : ℚ) + w n 0 + -(w n (0 : Fin (n+1)).succ : ℚ) + 0 = 0 := by
      exact_mod_cast hw
    linarith only [eq0, h, congrArg (fun a => k * a) hw']
  | succ i ih =>
    have h := hz i.succ
    have hw := laws n i.succ
    rw [step_eq] at h hw
    have hw' : (w n i.castSucc.succ : ℚ) + w n 0 + -(w n i.succ.succ : ℚ) +
        -(w n i.succ.succ : ℚ) = 0 := by exact_mod_cast hw
    linarith only [eq0, ih, h, congrArg (fun a => k * a) hw']

theorem primitive (n : ℕ) : Primitive (w n) := by
  intro d hd
  have h := dvd_sub (hd (Fin.last n).succ) (hd 0)
  rw [w_succ, w_zero, Fin.val_last, Nat.sub_self, pow_zero, add_sub_cancel_left] at h
  exact isUnit_iff_dvd_one.mpr h

theorem bounds (i : Fin (n+2)) : (2 : ℤ)^n ≤ w n i ∧ w n i ≤ 2^(n+1) := by
  have h : 0 < (2 : ℤ)^n := pow_pos (by decide) _
  rw [pow_succ]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [w_zero]
    omega
  · rw [w_succ]
    have lo : 0 < (2 : ℤ)^(n-j.val) := pow_pos (by decide) _
    have hi : (2 : ℤ)^(n-j.val) ≤ 2^n := pow_le_pow_right₀ (by decide) (Nat.sub_le _ _)
    omega

theorem positive (i : Fin (n+2)) : 0 < w n i :=
  lt_of_lt_of_le (pow_pos (by decide) _) (bounds i).1

theorem nonzero (i : Fin (n+2)) : w n i ≠ 0 := ne_of_gt (positive i)

theorem min_attained (n : ℕ) : ∃ i, |w n i| = 2^n :=
  ⟨0, (abs_of_pos (positive _)).trans (w_zero n)⟩

theorem max_attained (n : ℕ) : ∃ i, |w n i| = 2^(n+1) := by
  refine ⟨(0 : Fin (n+1)).succ, ?_⟩
  rw [abs_of_pos (positive _), w_succ, Fin.val_zero, Nat.sub_zero, pow_succ]
  ring

theorem abs_bounds (i : Fin (n+2)) : (2 : ℤ)^n ≤ |w n i| ∧ |w n i| ≤ 2^(n+1) := by
  rw [abs_of_pos (positive _)]
  exact bounds i

#print axioms laws
#print axioms ker
#print axioms primitive
#print axioms abs_bounds
#print axioms min_attained
#print axioms max_attained
end Q4.Rec
