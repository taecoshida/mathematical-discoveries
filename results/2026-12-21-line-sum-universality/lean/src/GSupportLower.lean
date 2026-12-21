import GCore
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace GQ
variable {q d V : ℕ} {S : Type*} {I : Type*} [DecidableEq I]

/-- Every set of axes is realized as the exact change set from any support point. -/
theorem Lines.change_set [AddCommMonoid S] {f : Grid q I → S}
    (hl : Lines f) {x : Grid q I} (hx : f x ≠ 0) (s : Finset I) :
    ∃ y, f y ≠ 0 ∧ ∀ i, y i ≠ x i ↔ i ∈ s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x,hx,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y,hy,he⟩ := ih
    have hyi : y i = x i := by by_contra h; exact hi ((he i).mp h)
    have ht : ∃ t, t ≠ y i ∧ f (Function.update y i t) ≠ 0 := by
      by_contra! h
      have hz := hl i y
      rw [Finset.sum_eq_single (y i) (fun t _ hne => h t hne) (by simp),
        Function.update_eq_self] at hz
      exact hy hz
    obtain ⟨t,ht,hz⟩ := ht
    refine ⟨_,hz,fun j => ?_⟩
    by_cases hj : j = i
    · subst j; simp [← hyi,ht]
    · simp [he j,hj]

theorem Lines.support_lower [Fintype I] [AddCommMonoid S] [DecidableEq S]
    {f : Grid q I → S} (hl : Lines f) (hf : f ≠ 0) :
    2 ^ Fintype.card I ≤ (Finset.univ.filter fun x => f x ≠ 0).card := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
  rw [← Finset.card_univ, ← Finset.card_powerset]
  apply Finset.card_le_card_of_surjOn (fun y : Grid q I => Finset.univ.filter fun i => y i ≠ x i)
  intro s _
  obtain ⟨y,hy,he⟩ := hl.change_set hx s
  exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,by ext i; simp [he i]⟩

theorem disjoint_lines_capacity [AddCommMonoid S] (f : Fin V → Grid q (Fin d) → S)
    (hl : ∀ v, Lines (f v)) (hn : ∀ v, f v ≠ 0)
    (hd : ∀ i j x, f i x ≠ 0 → f j x ≠ 0 → i = j) :
    V * 2^d ≤ q^d := by
  classical
  let a (v : Fin V) := Finset.univ.filter fun x => f v x ≠ 0
  have ha : ((Finset.univ : Finset (Fin V)) : Set (Fin V)).PairwiseDisjoint a := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun x hi hj =>
      hij (hd i j x (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  calc
    V * 2^d = ∑ _ : Fin V, 2^d := by simp
    _ ≤ ∑ v, (a v).card := Finset.sum_le_sum fun v _ => by
      simpa only [Fintype.card_fin] using (hl v).support_lower (hn v)
    _ = (Finset.univ.biUnion a).card := (Finset.card_biUnion ha).symm
    _ ≤ q^d := by simpa [Grid,Fintype.card_fun] using Finset.card_le_univ (Finset.univ.biUnion a)

/-- A signed coordinate-copy encoding of free variables has disjoint basis supports. -/
theorem signed_copy_capacity [CommRing S] [Nontrivial S]
    (W : (Fin V → S) → Grid q (Fin d) → S)
    (hl : ∀ y, Lines (W y))
    (hr : ∀ v, ∃ x, ∀ y, W y x = y v)
    (hs : ∀ x, (∀ y, W y x = 0) ∨ ∃ v, (∀ y, W y x = y v) ∨ (∀ y, W y x = -y v)) :
    V * 2^d ≤ q^d := by
  let e (i j : Fin V) : S := if j = i then 1 else 0
  apply disjoint_lines_capacity (fun i => W (e i)) (fun i => hl _)
  · intro i h
    obtain ⟨x,hx⟩ := hr i
    have h' := congrFun h x
    simp [hx,e] at h'
  · intro i j x hi hj
    rcases hs x with hz|⟨v,hv|hv⟩
    · exact (hi (hz _)).elim
    · simp [hv,e] at hi hj
      exact hi.symm.trans hj
    · simp [hv,e] at hi hj
      exact hi.symm.trans hj

theorem capacity_clog (h : V * 2^d ≤ q^d) :
    Nat.clog ((q+1)/2) V ≤ d := by
  apply Nat.clog_le_of_le_pow
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^d by positivity)
  rw [← mul_pow]
  exact h.trans (Nat.pow_le_pow_left (by omega) _)

#print axioms Lines.support_lower
#print axioms signed_copy_capacity
#print axioms capacity_clog
end GQ
