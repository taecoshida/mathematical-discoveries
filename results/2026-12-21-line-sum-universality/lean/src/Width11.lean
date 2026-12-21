import AxisSampler

/-! Uniform width 11 for the original block-repair sampler.
If the three dependency blocks do not fit, replace one target by its fallback.
Any obstruction to separating the modified triple would put the original
dependencies inside two blocks. -/
namespace AxisRank.Sampler
open Label
open scoped Classical
noncomputable section
variable {n : ℕ}

namespace Width

private theorem card5 (a b c d e : Label n) :
    ({a,b,c,d,e} : Finset (Label n)).card ≤ 5 := by
  repeat' refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact (Finset.card_singleton _).le

private def Small (x : Label n) := ((deps x).erase (p false)).card ≤ 4

private theorem small_or_base (x : Label n) : Small x ∨ deps x = base n := by
  unfold Small
  cases x with
  | vertex => left; simp [deps]
  | p b => cases b <;> simp [deps]
  | extra => exact .inr rfl
  | pair i b =>
    cases i using Fin.cases with
    | zero => exact .inr rfl
    | succ i =>
      left
      change ((levelBlock i).erase (p false)).card ≤ 4
      rw [Finset.card_erase_of_mem (by simp [levelBlock])]
      have h : (levelBlock i).card ≤ 5 := card5 ..
      omega
  | arm e =>
    left
    rw [Finset.card_erase_of_mem (by simp [deps, armBlock])]
    have h : (deps (arm e)).card ≤ 5 := card5 ..
    omega

private theorem erase6 (x : Label n) : ((deps x).erase (p false)).card ≤ 6 := by
  rcases small_or_base x with h|h
  · exact le_trans h (by decide)
  rw [Finset.card_erase_of_mem (by rw [h]; simp [base])]
  have := deps_card x
  omega

private theorem union_bound (x y : Label n) :
    (deps x ∪ deps y).card ≤
      ((deps x).erase (p false)).card + ((deps y).erase (p false)).card + 1 := by
  let s := deps x ∪ deps y
  have hs : s.card ≤ (s.erase (p false)).card + 1 := by
    by_cases h : p false ∈ s
    · exact (Finset.card_erase_add_one h).symm.le
    · simp [h]
  unfold s at hs
  rw [Finset.erase_union_distrib] at hs
  exact hs.trans (Nat.succ_le_succ (Finset.card_union_le _ _))

theorem pair_card (x y : Label n) : (deps x ∪ deps y).card ≤ 11 := by
  have := union_bound x y
  have := erase6 x
  have := erase6 y
  rcases small_or_base x with hx|hx <;> rcases small_or_base y with hy|hy
  · unfold Small at hx; omega
  · unfold Small at hx; omega
  · unfold Small at hy; omega
  · rw [hy, ← hx, Finset.union_self]
    exact (deps_card x).trans (by decide)

private theorem row_cover (r : Row n) :
    ∃ w : Label n, ∀ l ∈ rowSet r, deps l ⊆ deps w := by
  cases r with
  | baseE => exact ⟨extra, by simp [rowSet, deps, base]⟩
  | baseP => exact ⟨extra, by simp [rowSet, deps, base]⟩
  | star i b =>
    cases i using Fin.cases with
    | zero => exact ⟨extra, by simp [rowSet, deps, base]⟩
    | succ i => exact ⟨pair i.succ b, by simp [rowSet, deps, levelBlock]⟩
  | starV b => exact ⟨extra, by simp [rowSet, deps, base]⟩
  | starExtra b => exact ⟨extra, by cases b <;> simp [rowSet, deps, base]⟩
  | link i => exact ⟨pair i.succ false, by simp [rowSet, deps, levelBlock]⟩
  | spoke e => exact ⟨arm e, by simp [rowSet, deps, armBlock]⟩

private theorem square_cover (e : Edge n) :
    ∀ l ∈ squareSet e, deps l ⊆ deps (arm e) := by
  simp only [squareSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro _ (rfl|rfl|rfl|rfl)
  · simp [deps, armBlock]
  · simp [deps, armBlock]
  · exact Finset.Subset.refl _
  · simp [deps, armBlock_rev]

private theorem deps_closed (x : Label n) : ∀ l ∈ deps x, deps l ⊆ deps x := by
  have hbase : ∀ l ∈ base n, deps l ⊆ base n := by simp [base, deps]
  cases x with
  | vertex => simp [deps]
  | p b => cases b; · simp [deps]
           exact hbase
  | extra => exact hbase
  | pair i b =>
    cases i using Fin.cases with
    | zero => exact hbase
    | succ i => simp [levelBlock, deps]
  | arm e =>
    change ∀ l ∈ armBlock e, deps l ⊆ armBlock e
    intro l hl
    by_cases hu : l = p false
    · simp [hu, deps, armBlock]
    apply square_cover e
    simpa [squareSet, armBlock, hu] using hl

private theorem fallback_mem (x : Label n) : fallback x ∈ deps x := by
  cases x with
  | p b => cases b <;> simp [deps, fallback, base]
  | pair i b => cases i using Fin.cases <;> simp [deps, fallback, base, levelBlock]
  | _ => simp [deps, fallback, base, armBlock]

private def Large (x y z : Label n) : Prop := 11 < (deps x ∪ deps y ∪ deps z).card

variable {x y z : Label n}

private theorem Large.left (h : Large x y z) : Large y x z := by
  unfold Large at *
  rwa [Finset.union_comm (deps y) (deps x)]

private theorem Large.right (h : Large x y z) : Large x z y := by
  unfold Large at *
  rwa [Finset.union_right_comm]

private theorem Large.no_cover (h : Large x y z) (w : Label n)
    (hy : deps y ⊆ deps w) (hz : deps z ⊆ deps w) : False := by
  have hsub : deps x ∪ deps y ∪ deps z ⊆ deps x ∪ deps w :=
    Finset.union_subset
      (Finset.union_subset Finset.subset_union_left (hy.trans Finset.subset_union_right))
      (hz.trans Finset.subset_union_right)
  exact (Nat.not_le_of_lt h) ((Finset.card_le_card hsub).trans (pair_card x w))

private theorem Large.outside (h : Large x y z) : x ∉ deps y :=
  fun hx => h.right.left.no_cover y (deps_closed y x hx) (Finset.Subset.refl _)

private theorem Large.fallback_ne (h : Large x y z) : fallback x ≠ y :=
  fun he => h.left.outside (he ▸ fallback_mem x : y ∈ deps x)

private theorem Large.separate (h : Large x y z) :
    ∃ c, Allowed c ∧ Rainbow c (fallback x) y z := by
  apply separate_triple _ _ _ h.fallback_ne h.right.fallback_ne
  · rintro rfl
    exact h.no_cover y (Finset.Subset.refl _) (Finset.Subset.refl _)
  · rintro (⟨r,_,hy,hz⟩ | ⟨e,_,hy,hz⟩)
    · obtain ⟨w,hw⟩ := row_cover r
      exact h.no_cover w (hw _ hy) (hw _ hz)
    · exact h.no_cover (arm e) (square_cover e _ hy) (square_cover e _ hz)

private def Fits (x y z : Label n) : Prop :=
  ∃ (s : Finset (Label n)) (w : Tape n), s.card ≤ 11 ∧
    ∀ t : Tape n, (∀ l ∈ s, t l = w l) → Rainbow (sample t) x y z

private theorem Fits.left (h : Fits x y z) : Fits y x z := by
  obtain ⟨s,w,hs,hw⟩ := h
  refine ⟨s,w,hs,fun t ht => ?_⟩
  obtain ⟨a,b,c⟩ := hw t ht
  exact ⟨a.symm,c,b⟩

private theorem Fits.right (h : Fits x y z) : Fits x z y := by
  obtain ⟨s,w,hs,hw⟩ := h
  refine ⟨s,w,hs,fun t ht => ?_⟩
  obtain ⟨a,b,c⟩ := hw t ht
  exact ⟨b,a,c.symm⟩

/-- Both possible branches of the sampler yield the fallback's color at x.
The change at x is invisible on the two blocks forced by the coloring. -/
private theorem Large.reduce (h : Large x y z) (hy : Small y) (hz : Small z) : Fits x y z := by
  obtain ⟨c,hc,hr⟩ := h.separate
  let w : Tape n := fun l => if l = x then c (fallback x) else c l
  let s := deps y ∪ deps z
  refine ⟨insert x (insert (fallback x) s), w, ?_, fun t ht => ?_⟩
  · have hs : s.card ≤ 9 := by
      unfold s
      unfold Small at hy hz
      have := union_bound y z
      omega
    have := Finset.card_insert_le (fallback x) s
    have := Finset.card_insert_le x (insert (fallback x) s)
    omega
  have ht' : ∀ l ∈ s, t l = c l := by
    intro l hl
    rw [ht l (by simp [hl])]
    have hn : l ≠ x := by
      rintro rfl
      exact (Finset.notMem_union.mpr ⟨h.outside,h.right.outside⟩) hl
    simp [w,hn]
  have hx : sample t x = c (fallback x) := by
    have ha : t x = c (fallback x) := by rw [ht x (by simp)]; simp [w]
    have hb : t (fallback x) = c (fallback x) := by
      rw [ht _ (by simp)]
      simp [w]
    simp [sample,ha,hb]
  unfold Rainbow
  rw [hx, forced hc ht' (x := y) Finset.subset_union_left,
    forced hc ht' (x := z) Finset.subset_union_right]
  exact hr

private theorem Large.fits (h : Large x y z) : Fits x y z := by
  have mark {a b : Label n} (ha : deps a = base n) (hab : a ∉ deps b) : Small b := by
    rcases small_or_base b with hb|hb
    · exact hb
    · exact (hab (by rw [hb, ← ha]; exact mem_deps a)).elim
  rcases small_or_base y with hy|hy
  · rcases small_or_base z with hz|hz
    · exact h.reduce hy hz
    · exact (h.right.left.reduce (mark hz h.right.left.outside) hy).left.right
  · exact (h.left.reduce (mark hy h.left.outside) (mark hy h.left.right.outside)).left

end Width
open Width

/-- All demand types for the unmodified ternary sampler admit a successful
cylinder obtained by fixing at most eleven tape positions. -/
theorem cylinder11 (d : Demand n) :
    ∃ (s : Finset (Label n)) (w : Tape n), s.card ≤ 11 ∧
      ∀ t : Tape n, (∀ l ∈ s, t l = w l) → meets d (sample t) := by
  obtain ⟨c,hc,hd⟩ := feasible_meets separate_triple d
  rcases d with ⟨x,y⟩ | ⟨r,x⟩ | ⟨x,y,z⟩
  · refine ⟨deps x ∪ deps y, c, pair_card x y, fun t ht hxy => ?_⟩
    rw [forced hc ht (x := x) Finset.subset_union_left,
      forced hc ht (x := y) Finset.subset_union_right]
    exact hd hxy
  · obtain ⟨w,hw⟩ := row_cover r
    refine ⟨deps w ∪ deps x, c, pair_card w x, fun t ht hx l hl => ?_⟩
    rw [forced hc ht ((hw l hl).trans Finset.subset_union_left),
      forced hc ht (x := x) Finset.subset_union_right]
    exact hd hx l hl
  · by_cases h : (deps x ∪ deps y ∪ deps z).card ≤ 11
    · refine ⟨deps x ∪ deps y ∪ deps z, c, h, fun t ht hxy hxz hyz hp => ?_⟩
      unfold Rainbow
      have hsub : deps x ∪ deps y ⊆ deps x ∪ deps y ∪ deps z := Finset.subset_union_left
      rw [forced hc ht (x := x) (Finset.subset_union_left.trans hsub),
        forced hc ht (x := y) (Finset.subset_union_right.trans hsub),
        forced hc ht (x := z) Finset.subset_union_right]
      exact hd hxy hxz hyz hp
    · obtain ⟨s,w,hs,hw⟩ := Large.fits (x := x) (y := y) (z := z) (Nat.lt_of_not_ge h)
      exact ⟨s,w,hs,fun t ht _ _ _ _ => hw t ht⟩

#print axioms Width.pair_card
#print axioms cylinder11

end
end AxisRank.Sampler
