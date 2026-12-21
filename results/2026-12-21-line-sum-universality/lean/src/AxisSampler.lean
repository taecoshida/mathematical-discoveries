import TapeRepair

/-! Local forcing for uniform ternary tapes. All the labels in any row depend on a
single block of at most seven coordinates. Three arbitrary labels need at most 21. -/
namespace AxisRank.Sampler
open Label
open scoped Classical
noncomputable section
variable {n : ℕ}

private theorem card7 (a b c d e f g : Label n) :
    ({a,b,c,d,e,f,g} : Finset (Label n)).card ≤ 7 := by
  repeat' refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact (Finset.card_singleton _).le

private theorem card5 (a b c d e : Label n) :
    ({a,b,c,d,e} : Finset (Label n)).card ≤ 7 := by
  repeat' refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  simp

theorem deps_card (l : Label n) : (deps l).card ≤ 7 := by
  cases l with
  | vertex => simp [deps]
  | p b =>
    cases b
    · simp [deps]
    · exact card7 ..
  | extra => exact card7 ..
  | pair i b =>
    cases i using Fin.cases with
    | zero => exact card7 ..
    | succ i => exact card5 ..
  | arm => exact card5 ..

theorem mem_deps (l : Label n) : l ∈ deps l := by
  cases l with
  | p b => cases b <;> simp [deps, base]
  | pair i b => cases i using Fin.cases <;> cases b <;> simp [deps, base, levelBlock]
  | _ => simp [deps, base, armBlock]

theorem forced {c t : Tape n} (hc : Allowed c) {s : Finset (Label n)}
    (h : ∀ l ∈ s, t l = c l) {x : Label n} (hx : deps x ⊆ s) : sample t x = c x := by
  have he : Extends t (deps x) := ⟨c,hc,fun l hl => h l (hx hl)⟩
  rw [sample, ite_eq_left he, h x (hx (mem_deps x))]

theorem row_block (r : Row n) :
    ∃ s : Finset (Label n), s.card ≤ 7 ∧ ∀ l ∈ rowSet r, deps l ⊆ s := by
  cases r with
  | baseE => exact ⟨base n, card7 .., by simp [rowSet, deps, base]⟩
  | baseP => exact ⟨base n, card7 .., by simp [rowSet, deps, base]⟩
  | star i b =>
    cases i using Fin.cases with
    | zero => exact ⟨base n, card7 .., by simp [rowSet, deps, base]⟩
    | succ i => exact ⟨levelBlock i, card5 .., by simp [rowSet, deps, levelBlock]⟩
  | starV b => exact ⟨base n, card7 .., by simp [rowSet, deps, base]⟩
  | starExtra b => exact ⟨base n, card7 .., by cases b <;> simp [rowSet, deps, base]⟩
  | link i => exact ⟨levelBlock i, card5 .., by simp [rowSet, deps, levelBlock]⟩
  | spoke e => exact ⟨armBlock e, card5 .., by simp [rowSet, deps, armBlock]⟩

private theorem leftSubset (s t : Finset (Label n)) : s ⊆ s ∪ t := Finset.subset_union_left
private theorem rightSubset (s t : Finset (Label n)) : t ⊆ s ∪ t := Finset.subset_union_right

theorem cylinder21 (d : Demand n) :
    ∃ (s : Finset (Label n)) (w : Tape n), s.card ≤ 21 ∧
      ∀ t : Tape n, (∀ l ∈ s, t l = w l) → meets d (sample t) := by
  obtain ⟨c,hc,hd⟩ := feasible_meets separate_triple d
  rcases d with ⟨x,y⟩ | ⟨r,x⟩ | ⟨x,y,z⟩
  · refine ⟨deps x ∪ deps y, c, ?_, fun t ht hxy => ?_⟩
    · have := Finset.card_union_le (deps x) (deps y)
      have := deps_card x
      have := deps_card y
      omega
    rw [forced hc ht (leftSubset (deps x) (deps y)),
      forced hc ht (rightSubset (deps x) (deps y))]
    exact hd hxy
  · obtain ⟨s,hs,hrow⟩ := row_block r
    refine ⟨s ∪ deps x, c, ?_, fun t ht hx l hl => ?_⟩
    · have := Finset.card_union_le s (deps x)
      have := deps_card x
      omega
    rw [forced hc ht ((hrow l hl).trans (leftSubset s (deps x))),
      forced hc ht (rightSubset s (deps x))]
    exact hd hx l hl
  · refine ⟨deps x ∪ deps y ∪ deps z, c, ?_, fun t ht hxy hxz hyz hp => ?_⟩
    · have := Finset.card_union_le (deps x) (deps y)
      have := Finset.card_union_le (deps x ∪ deps y) (deps z)
      have := deps_card x
      have := deps_card y
      have := deps_card z
      omega
    unfold Rainbow
    have hsub := leftSubset (deps x ∪ deps y) (deps z)
    rw [forced hc ht ((leftSubset (deps x) (deps y)).trans hsub),
      forced hc ht ((rightSubset (deps x) (deps y)).trans hsub),
      forced hc ht (rightSubset (deps x ∪ deps y) (deps z))]
    exact hd hxy hxz hyz hp

theorem cylinder (d : Demand n) :
    ∃ (s : Finset (Label n)) (w : Tape n), s.card ≤ 25 ∧
      ∀ t : Tape n, (∀ l ∈ s, t l = w l) → meets d (sample t) := by
  obtain ⟨s,w,hs,hw⟩ := cylinder21 d
  exact ⟨s,w,by omega,hw⟩

#print axioms cylinder21
#print axioms cylinder

end
end AxisRank.Sampler
