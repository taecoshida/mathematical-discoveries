import QConcreteDefs
import Mathlib.Data.Fintype.EquivFin

namespace GQ

abbrev Occ (q R : ℕ) := Fin R × Fin q
abbrev aRows (q R : ℕ) := 2 * (R*q)
abbrev aVars (q R V : ℕ) := R + V + 3 * (R*q)
abbrev AVar (q R V : ℕ) := Fin R ⊕ Fin V ⊕ Occ q R ⊕ Occ q R ⊕ Occ q R

noncomputable def aEquiv (q R V : ℕ) : AVar q R V ≃ Fin (aVars q R V) :=
  Fintype.equivFinOfCardEq (by simp [AVar, Occ, aVars]; omega)

noncomputable def aRowEquiv (q R : ℕ) : (Occ q R ⊕ Occ q R) ≃ Fin (aRows q R) :=
  Fintype.equivFinOfCardEq (by simp [Occ, aRows]; omega)

noncomputable def aA (q V : ℕ) {R : ℕ} (r : Fin R) := aEquiv q R V (.inl r)
noncomputable def aB (q R : ℕ) {V : ℕ} (v : Fin V) := aEquiv q R V (.inr (.inl v))
noncomputable def aC (V : ℕ) {q R : ℕ} (e : Occ q R) := aEquiv q R V (.inr (.inr (.inl e)))
noncomputable def aD (V : ℕ) {q R : ℕ} (e : Occ q R) := aEquiv q R V (.inr (.inr (.inr (.inl e))))
noncomputable def aE (V : ℕ) {q R : ℕ} (e : Occ q R) := aEquiv q R V (.inr (.inr (.inr (.inr e))))

variable {q R V : ℕ} {S : Type*}

theorem aCases {P : Fin (aVars q R V) → Prop} (hA : ∀ r, P (aA q V r))
    (hB : ∀ v, P (aB q R v)) (hC : ∀ e, P (aC V e))
    (hD : ∀ e, P (aD V e)) (hE : ∀ e, P (aE V e)) (i : Fin (aVars q R V)) : P i := by
  obtain ⟨r|v|e|e|e,rfl⟩ := (aEquiv q R V).surjective i
  · exact hA r
  · exact hB v
  · exact hC e
  · exact hD e
  · exact hE e

noncomputable def aPack (A : Fin R → S) (B : Fin V → S) (C D E : Occ q R → S)
    (i : Fin (aVars q R V)) : S :=
  Sum.elim A (Sum.elim B (Sum.elim C (Sum.elim D E))) ((aEquiv q R V).symm i)

variable (A : Fin R → S) (B : Fin V → S) (C D E : Occ q R → S)
@[simp] theorem aPack_A (r) : aPack A B C D E (aA q V r) = A r := by
  simp [aPack,aA]
@[simp] theorem aPack_B (v) : aPack A B C D E (aB q R v) = B v := by
  simp [aPack,aB]
@[simp] theorem aPack_C (e) : aPack A B C D E (aC V e) = C e := by
  simp [aPack,aC]
@[simp] theorem aPack_D (e) : aPack A B C D E (aD V e) = D e := by
  simp [aPack,aD]
@[simp] theorem aPack_E (e) : aPack A B C D E (aE V e) = E e := by
  simp [aPack,aE]

variable (row : Fin R → Fin q → Option (Fin V × Bool)) (sgn : Occ q R → Bool)

def aTriple (p : Option (Fin (aVars q R V) × Bool)) (c d : Fin (aVars q R V)) :
    Fin 4 → Option (Fin (aVars q R V) × Bool)
  | 0 => p
  | 1 => some (c,false)
  | 2 => some (d,false)
  | _ => none

noncomputable def assembleRow : Q4.RowMap (aRows q R) (aVars q R V) := fun i =>
  Sum.elim (fun e => aTriple (some (aA q V e.1,true)) (aC V e) (aD V e))
    (fun e => aTriple ((row e.1 e.2).map (fun p => (aB q R p.1,sgn e))) (aC V e) (aE V e))
    ((aRowEquiv q R).symm i)

variable [AddCommGroup S]

theorem aLaws (y : Fin (aVars q R V) → S) :
    Q4.RowLaws (assembleRow row sgn) y ↔ ∀ e : Occ q R,
      y (aD V e) = y (aA q V e.1) - y (aC V e) ∧
      y (aE V e) = (match row e.1 e.2 with
        | none => 0
        | some (v,_) => if sgn e then y (aB q R v) else -y (aB q R v)) - y (aC V e) := by
  unfold Q4.RowLaws
  rw [← (aRowEquiv q R).forall_congr_right, Sum.forall, ← forall_and]
  apply forall_congr'
  intro e
  cases h : row e.1 e.2 with
  | none => simp [assembleRow, Q4.rowEval, aTriple, h, sub_eq_add_neg, add_neg_eq_zero, eq_comm]
  | some p =>
    obtain ⟨v,b⟩ := p
    cases hs : sgn e <;> simp [assembleRow, Q4.rowEval, aTriple, h, hs, sub_eq_add_neg, add_neg_eq_zero, eq_comm]

end GQ
