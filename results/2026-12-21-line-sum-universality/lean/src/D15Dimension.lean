import GSupportLower
import GBox4
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Group.Fin.Basic

namespace GQ.Free
open GQ.Star
variable {q d V : ℕ} {G : Type*} [AddCommGroup G]
abbrev Word (q d : ℕ) := Grid (q/2) (Fin d)
abbrev Code (q d V : ℕ) := Fin V ↪ Word q d

theorem code_exists (h : V ≤ (q/2)^d) : Nonempty (Code q d V) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa [Word,Grid,Fintype.card_fun] using h

variable (c : Code q d V)
def lo (v : Fin V) : Grid q (Fin d) := fun i => ⟨2 * (c v i).val, by omega⟩
def hi (v : Fin V) : Grid q (Fin d) := fun i => ⟨2 * (c v i).val + 1, by omega⟩
def B (v : Fin V) (x : Grid q (Fin d)) : ℤ := box (lo c v) (hi c v) x
def W (y : Fin V → G) (x : Grid q (Fin d)) : G := ∑ v, B c v x • y v
def M : Grid q (Fin d) → ℤ := W c (fun _ => 1)

theorem distinct (v : Fin V) (i : Fin d) : lo c v i ≠ hi c v i := by
  intro h
  have e := congrArg Fin.val h
  simp [lo,hi] at e

@[simp] theorem B_lo (v : Fin V) : B c v (lo c v) = 1 := box_at_lo _ _

theorem digit {v : Fin V} {x : Grid q (Fin d)} (h : B c v x ≠ 0) (i : Fin d) :
    (c v i).val = (x i).val / 2 := by
  have e : x i = lo c v i ∨ x i = hi c v i := by
    by_contra! he
    exact h (box_zero.mpr ⟨i,he⟩)
  rcases e with e | e <;> rw [e] <;> simp only [lo,hi] <;> omega

theorem unique {v w : Fin V} {x : Grid q (Fin d)} (h : B c v x ≠ 0) (k : B c w x ≠ 0) : v = w :=
  c.injective (funext fun i => Fin.ext ((digit c h i).trans (digit c k i).symm))

theorem W_at {v : Fin V} {x : Grid q (Fin d)} (h : B c v x ≠ 0) (y : Fin V → G) :
    W c y x = B c v x • y v := by
  apply Finset.sum_eq_single v _ (by simp)
  intro w _ hw
  have e : B c w x = 0 := by by_contra k; exact hw (unique c k h)
  simp [e]

@[simp] theorem probe (y : Fin V → G) (v : Fin V) : W c y (lo c v) = y v := by
  rw [W_at c (v := v) (by simp), B_lo, one_zsmul]

theorem lines (y : Fin V → G) : Lines (W c y) := by
  intro i x
  unfold W B
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro v _
  rw [← Finset.sum_smul,box_lines (R := ℤ) _ _ (distinct c v) i x,zero_smul]

theorem slot (x : Grid q (Fin d)) :
    (∀ y : Fin V → G, W c y x = 0) ∨ ∃ v, (∀ y : Fin V → G, W c y x = y v) ∨
      (∀ y : Fin V → G, W c y x = -y v) := by
  by_cases h : ∃ v, B c v x ≠ 0
  · obtain ⟨v,h⟩ := h
    have ha : |B c v x| = 1 := (box_abs _ _ _).resolve_left h
    rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp ha with e|e
    · exact .inr ⟨v,.inl fun y => by simp [W_at c h,e]⟩
    · exact .inr ⟨v,.inr fun y => by simp [W_at c h,e]⟩
  · push Not at h
    exact .inl fun y => by simp [W,h]

def Feasible (q d V : ℕ) (S : Type*) [AddCommGroup S] : Prop :=
  ∃ f : (Fin V → S) → Grid q (Fin d) → S, (∀ y, Lines (f y)) ∧
    (∀ v, ∃ x, ∀ y, f y x = y v) ∧
    ∀ x, (∀ y, f y x = 0) ∨ ∃ v, (∀ y, f y x = y v) ∨ (∀ y, f y x = -y v)

theorem feasible_of_le (h : V ≤ (q/2)^d) : Feasible q d V G := by
  obtain ⟨a⟩ := code_exists h
  exact ⟨W a,lines a,fun v => ⟨lo a v,fun y => probe a y v⟩,slot a⟩

theorem feasible_capacity [Nontrivial G] (h : Feasible q d V G) : V * 2^d ≤ q^d := by
  obtain ⟨f,hl,hr,hs⟩ := h
  obtain ⟨a,ha⟩ := exists_ne (0 : G)
  let e (i j : Fin V) := if j = i then a else 0
  apply disjoint_lines_capacity (fun i => f (e i)) (fun i => hl _)
  · intro i hh
    obtain ⟨x,hx⟩ := hr i
    simpa [hx,e,ha] using congrFun hh x
  · intro i j x hi hj
    rcases hs x with hz|⟨v,hv|hv⟩
    · exact (hi (hz _)).elim
    · simp [hv,e,ha] at hi hj
      exact hi.symm.trans hj
    · simp [hv,e,ha] at hi hj
      exact hi.symm.trans hj

theorem feasible_bounds {S : Type*} [AddCommGroup S] [Nontrivial S] (hq : 4 ≤ q) :
    (Feasible q d V S → Nat.clog ((q+1)/2) V ≤ d) ∧
    (Nat.clog (q/2) V ≤ d → Feasible q d V S) := by
  constructor
  · exact fun h => capacity_clog (feasible_capacity h)
  · exact fun h => feasible_of_le ((Nat.clog_le_iff_le_pow (by omega : 1 < q/2)).mp h)

theorem feasible_even_iff {S : Type*} [AddCommGroup S] [Nontrivial S] (hq : 4 ≤ q)
    (he : q % 2 = 0) : Feasible q d V S ↔ Nat.clog (q/2) V ≤ d := by
  obtain ⟨a,b⟩ := feasible_bounds (S := S) (V := V) (d := d) hq
  rw [show (q+1)/2 = q/2 by omega] at a
  exact ⟨a,b⟩

#print axioms feasible_even_iff
end GQ.Free
