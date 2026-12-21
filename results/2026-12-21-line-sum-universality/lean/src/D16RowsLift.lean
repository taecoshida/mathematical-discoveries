import D16RowsFaces
namespace GQ.SignedRows
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
variable {R V W : ℕ} (row : Rows R V W)
abbrev Index (R V W : ℕ) := Fin V ⊕ Fin R × Fin W × Fin 2
def place : Index R V W → Cube R V W 2
  | .inl v => center v
  | .inr (i,j,t) => node row i j t
theorem place_inj : Function.Injective (place row) := by
  rintro (v|⟨i,j,t⟩) (w|⟨k,l,s⟩) e
  · exact congrArg Sum.inl (center_inj e)
  · exact (cn row _ _ _ _ e).elim
  · exact (cn row _ _ _ _ e.symm).elim
  · obtain ⟨rfl,rfl,rfl⟩ := (node_eq row).mp e
    rfl
variable {G : Type} [AddCommGroup G] (x : Fin V → G)
def middle (i : Fin R) (j : Fin W) : G :=
  match row i j with
  | some (v,true) => -x v
  | _ => 0
def val : Index R V W → G
  | .inl v => x v
  | .inr (i,j,t) => if t = 0 then rowEval (row i) x j else middle row x i j
def fill : Cube R V W 2 → G := Function.extend (place row) (val row x) (fun _ => 0)
@[simp] theorem fill_center (v) : fill row x (center v) = x v :=
  (place_inj row).extend_apply (val row x) (fun _ => 0) (.inl v)
theorem fill_node (i j t) : fill row x (node row i j t) =
    if t = 0 then rowEval (row i) x j else middle row x i j :=
  (place_inj row).extend_apply (val row x) (fun _ => 0) (.inr (i,j,t))
theorem fill_sparse : Sparse row (fill row x) := by
  intro u hu
  by_cases h : u ∈ Set.range (place row)
  · obtain ⟨v|⟨i,j,t⟩,rfl⟩ := h
    · exact (hu (.inl ⟨v,rfl⟩)).elim
    · change fill row x (node row i j t) = 0
      rw [fill_node]
      cases he : row i j with
      | none => simp [rowEval,middle,he]
      | some p =>
        obtain ⟨v,b⟩ := p
        have hn : ¬(t = 0 ∨ b = true) :=
          fun hh => hu (.inr ⟨i,j,t,v,b,rfl,he,hh⟩)
        simp [middle,he,not_or.mp hn |>.1,Bool.eq_false_iff.mpr (not_or.mp hn).2]
  · exact Function.extend_apply' _ _ _ h
theorem fill_missing (hx : RowLaws row x) : MissingFaces (mask row) (fill row x) := by
  intro z hz
  rw [mask_zero] at hz
  have hs := fill_sparse row x
  cases hz with
  | absent u hu => rw [singleton_sum]; exact hs _ hu
  | tie i j v b e =>
    rw [first_sum row _ hs e,fill_center,fill_node]
    cases b <;> simp [tip,middle,rowEval,e]
  | flip i j v e =>
    rw [vertical_sum row _ hs,fill_node,fill_node]
    simp [middle,rowEval,e]
  | law i =>
    rw [slice_sum row _ hs]
    simp only [fill_node,ite_true]; exact hx i
variable {a : Cube R V W 2 → G}
theorem missing_sparse (h : MissingFaces (mask row) a) : Sparse row a := by
  intro u hu
  rw [← singleton_sum a]
  exact h _ ((mask_zero row _).mpr (.absent u hu))
theorem kept_node (i j t) (h : Kept row (node row i j t)) :
    ∃ v b, row i j = some (v,b) ∧ (t = 0 ∨ b = true) := by
  rcases h with ⟨v,e⟩|⟨k,l,s,v,b,e,hv,hs⟩
  · exact (cn row _ _ _ _ e.symm).elim
  · obtain ⟨rfl,rfl,rfl⟩ := (node_eq row).mp e
    exact ⟨v,b,hv,hs⟩
theorem forced (h : MissingFaces (mask row) a) (i j) :
    a (node row i j 0) = rowEval (row i) (a ∘ center) j ∧
    a (node row i j 1) = middle row (a ∘ center) i j := by
  have hs := missing_sparse row h
  cases e : row i j with
  | none =>
    have hz (t) : a (node row i j t) = 0 := by
      apply hs
      intro hk
      obtain ⟨v,b,hb,_⟩ := kept_node row _ _ _ hk
      simp [e] at hb
    simp [hz,rowEval,middle,e]
  | some p =>
    obtain ⟨v,b⟩ := p
    have ht := h _ ((mask_zero row _).mpr (.tie i j v b e))
    rw [first_sum row _ hs e] at ht
    have htip := eq_neg_of_add_eq_zero_right ht
    cases b with
    | false =>
      have hz : a (node row i j 1) = 0 := by
        apply hs
        intro hk
        obtain ⟨w,b,hb,hb'⟩ := kept_node row _ _ _ hk
        simp_all
      simp [rowEval,middle,e,hz]; exact htip
    | true =>
      have hv := h _ ((mask_zero row _).mpr (.flip i j v e))
      rw [vertical_sum row _ hs] at hv
      have h1 : a (node row i j 1) = -a (center v) := htip
      rw [h1] at hv
      simp [rowEval,middle,e,h1,neg_add_eq_zero.mp hv]
theorem recover (h : MissingFaces (mask row) a) :
    RowLaws row (a ∘ center) ∧ fill row (a ∘ center) = a := by
  have hs := missing_sparse row h
  constructor
  · intro i
    have he := h _ ((mask_zero row _).mpr (.law i))
    rw [slice_sum row _ hs] at he
    simpa only [(fun j => (forced row h i j).1)] using he
  · funext u
    by_cases hu : Kept row u
    · rcases hu with ⟨v,rfl⟩|⟨i,j,t,v,b,rfl,_,_⟩
      · exact fill_center row _ _
      · rw [fill_node]
        have hh := forced row h i j
        rcases (by decide : ∀ s : Fin 2, s = 0 ∨ s = 1) t with rfl|rfl
        · exact hh.1.symm
        · exact hh.2.symm
    · rw [hs _ hu,fill_sparse row _ _ hu]
end
end GQ.SignedRows
