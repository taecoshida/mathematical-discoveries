import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
namespace LRCompression
variable {D T : Type*} [Fintype T]

/-- All words of length m that miss a demand. -/
noncomputable def missed (good : D → T → Prop) [DecidableRel good] (m : ℕ) (d : D) :
    Finset (Fin m → T) := by
  exact Finset.univ.filter (fun w => ∀ i, ¬ good d (w i))

/-- Number of words that miss a demand is exactly the m-th power
of the number of bad trials. -/
theorem missed_card (good : D → T → Prop) [DecidableRel good] (m : ℕ) (d : D) :
    (missed good m d).card =
      (Fintype.card {t : T // ¬ good d t}) ^ m := by
  let e : {w : Fin m → T // w ∈ missed good m d} ≃ (Fin m → {t : T // ¬ good d t}) :=
  { toFun := fun w i => ⟨w.1 i, (Finset.mem_filter.mp w.2).2 i⟩
    invFun := fun w => ⟨fun i => (w i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (w i).2⟩⟩
    left_inv := by intro w; rfl
    right_inv := by intro w; rfl }
  calc
    (missed good m d).card = Fintype.card {w : Fin m → T // w ∈ missed good m d} := by simp
    _ = Fintype.card (Fin m → {t : T // ¬ good d t}) := Fintype.card_congr e
    _ = _ := Fintype.card_pi_const _ _

/-- Counting form of the finite union bound. -/
theorem finite_cover [Fintype D] [DecidableEq T] (good : D → T → Prop) [DecidableRel good] (m : ℕ)
    (h : (∑ d : D, (Fintype.card {t : T // ¬ good d t}) ^ m) < (Fintype.card T) ^ m) :
    ∃ w : Fin m → T, ∀ d : D, ∃ i, good d (w i) := by
  let bad := Finset.univ.biUnion (missed good m)
  have hb : bad.card ≤ ∑ d : D, (Fintype.card {t : T // ¬ good d t}) ^ m := by
    calc
      bad.card ≤ ∑ d : D, (missed good m d).card := Finset.card_biUnion_le
      _ = _ := by simp only [missed_card]
  have hlt : bad.card < (Finset.univ : Finset (Fin m → T)).card := by
    rw [Finset.card_univ, Fintype.card_pi_const]
    exact lt_of_le_of_lt hb h
  have hex : ∃ w : Fin m → T, w ∉ bad := by
    apply Classical.byContradiction
    intro hn
    apply (not_le_of_gt hlt)
    exact Finset.card_le_card (fun w _ => Classical.not_not.mp (not_exists.mp hn w))
  obtain ⟨w,hwb⟩ := hex
  have hw : w ∈ (Finset.univ : Finset (Fin m → T)) := Finset.mem_univ _
  refine ⟨w, ?_⟩
  intro d
  apply Classical.byContradiction
  intro hn
  apply hwb
  exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hw, not_exists.mp hn⟩⟩

#print axioms missed_card
#print axioms finite_cover
end LRCompression
