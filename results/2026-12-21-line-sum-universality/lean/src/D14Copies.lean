import GUniversal
import GSupportLower
namespace GQ
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
variable {q R V : ℕ} (hq : 4 ≤ q) (T : FullTile q) (row : Fin R → Fin q → Option (Fin V × Bool))

private theorem bothSigns {I : Type} [DecidableEq I] {f : Grid q I → ℤ}
    (hl : Lines f) {x : Grid q I} (hx : f x ≠ 0) (i : I) (b : Bool) :
    ∃ t, 0 < (if b then f (Function.update x i t) else -f (Function.update x i t)) := by
  let g := fun t => if b then f (Function.update x i t) else -f (Function.update x i t)
  have hz : ∑ t, g t = 0 := by cases b <;> simp [g,Finset.sum_neg_distrib,hl i x]
  change ∃ t, 0 < g t
  by_contra! h
  have he : g (x i) ≠ 0 := by cases b <;> simp [g,hx]
  have hn := Finset.sum_neg' (s := Finset.univ) (fun t _ => h t)
    ⟨x i,Finset.mem_univ _,lt_of_le_of_ne (h _) he⟩
  exact (ne_of_lt hn) hz

abbrev UAux (q R V : ℕ) := Q4.CAxes (aRows q R) (aVars q R V)

def UCopy (v : Fin V) (b : Bool) (x : Grid q (Fin (UDim q R V))) : Prop :=
  ∀ (S : Type) [CommRing S] (y : Fin V → S), uW hq T row y x = if b then y v else -y v

private theorem copy_of_sign (v : Fin V) (b : Bool) (x : Grid q (Fin (UDim q R V)))
    (h : let w := uW hq T row (fun i => if i = v then (1 : ℤ) else 0) x
         0 < if b then w else -w) : UCopy hq T row v b x := by
  dsimp only at h
  rcases u_slot hq T row x with e|⟨i,e|e⟩
  · simp [e] at h
  · rw [e] at h
    by_cases hi : i = v
    · subst i; cases b <;> simp_all [UCopy]
    · simp [hi] at h
  · rw [e] at h
    by_cases hi : i = v
    · subst i; cases b <;> simp_all [UCopy]
    · simp [hi] at h

/-- At least half a binary cube of copies per sign, without row laws. -/
theorem u_copy_count (v : Fin V) (b : Bool) :
    2 ^ (UDim q R V - 1) ≤ Set.ncard {x | UCopy hq T row v b x} := by
  classical
  let A := UAux q R V
  let z := liftProbe hq (aRows q R) (aB q R v)
  let e := uAxes q R V
  let read := fun x : Grid q (Fin (UDim q R V)) =>
    Finset.univ.filter fun i : Fin 4 ⊕ A => Sum.elim
      (fun j => x (e (.inl j)) ≠ T.base j)
      (fun j => x (e (.inr (some j))) ≠ z (some j)) i
  have hd : UDim q R V - 1 = Fintype.card (Fin 4 ⊕ A) := by
    have hh := Fintype.card_congr e
    change Fintype.card (Fin 4 ⊕ Option A) = Fintype.card (Fin (UDim q R V)) at hh
    simp only [Fintype.card_sum,Fintype.card_option,Fintype.card_fin] at hh
    rw [Fintype.card_sum,Fintype.card_fin]
    omega
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _), hd, ← Finset.card_univ, ← Finset.card_powerset]
  apply Finset.card_le_card_of_surjOn read
  intro s _
  obtain ⟨c,hc,ec⟩ := T.bl.change_set (x := T.base) (by simp [T.bb])
    (Finset.univ.filter fun i => Sum.inl i ∈ s)
  let y := fun i => if i = v then (1 : ℤ) else 0
  let f := fun w : Grid q (Option A) =>
    liftW hq (assembleRow row (T.toTile.sign row)) (T.packG row y) (join c w)
  have hl : Lines f := by
    simp only [f,liftW,left_join,right_join]
    exact pad_lines hq (four_lines.mpr (Q4.isoW_lines _ _ (T.packG_laws row y c)))
  have hz : f z ≠ 0 := by simp [f,z,FullTile.packG,FullTile.vbG,y,hc]
  obtain ⟨w,hw,ew⟩ := hl.change_set hz
    (Finset.univ.filter fun i => ∃ j : A, i = some j ∧ Sum.inr j ∈ s)
  obtain ⟨t,ht⟩ := bothSigns hl hw none b
  let a := join c (Function.update w none t)
  refine ⟨a ∘ e.symm,?_,?_⟩
  · simp only [Finset.mem_coe,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
    apply copy_of_sign
    have he : (a ∘ e.symm) ∘ uAxes q R V = a := by funext i; simp [Function.comp_def,e]
    simp only [uW,he]
    exact ht
  · apply Finset.ext
    intro i
    simp only [read,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply,Equiv.symm_apply_apply]
    cases i with
    | inl j => change c j ≠ T.base j ↔ _
               simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using ec j
    | inr j => change Function.update w none t (some j) ≠ z (some j) ↔ _
               simp [ew]

#print axioms u_copy_count
end GQ
