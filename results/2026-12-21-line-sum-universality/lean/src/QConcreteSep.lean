import QConcreteDefs
import QRouting
import QSplit
import QGlue

namespace Q4
variable {R V : ℕ} {row : RowMap R V} {w : Fin V → ℤ}

theorem mask_sep {f g : Grid (CAxes R V) → ℤ}
    {lo hi lo' hi' : Grid (Addr R V)}
    (hm : TwoMasks lo hi lo' hi')
    (hf : ∀ x, f x ≠ 0 → InBox lo hi (right x))
    (hg : ∀ x, g x ≠ 0 → InBox lo' hi' (right x)) :
    LineSeparated f g := by
  apply separator_of_two_axes
  intro x y hx hy
  obtain ⟨i,j,hij,ha,hb⟩ := hm
  refine ⟨Sum.inr i, Sum.inr j, by simpa using hij, ?_, ?_⟩
  · intro he
    exact ha (x (Sum.inr i)) (hf x hx i) (by simpa only [right,he] using hg y hy i)
  · intro he
    exact hb (x (Sum.inr j)) (hf x hx j) (by simpa only [right,he] using hg y hy j)

theorem row_mask (r : Fin R) (x : Grid (CAxes R V))
    (hx : fComp row w (.inl r) x ≠ 0) : InBox (rlo r) (rhi r) (right x) := by
  apply (box_ne_zero_iff (A := ℤ)).mp
  intro hz
  apply hx
  simp [fComp,rowRef,rowTensor,tensor,rowAddr,hz]

theorem var_mask (v : Fin V) (x : Grid (CAxes R V))
    (hx : fComp row w (.inr v) x ≠ 0) : InBox (vlo v) (vhi v) (right x) := by
  apply (box_ne_zero_iff (A := ℤ)).mp
  intro hz
  apply hx
  simp [fComp,varBase,tensor,varAddr,hz]

theorem wire_mask (r : Fin R) (j : Fin 4) (v : Fin V) (b : Bool)
    (he : row r j = some (v,b)) (x : Grid (CAxes R V))
    (hx : hComp row w (r,j) x ≠ 0) :
    InBox (hlo r v j) (hhi r v j (route r v j b)) (right x) := by
  apply (box_ne_zero_iff (A := ℤ)).mp
  intro hz
  apply hx
  simp [hComp,occValue,wireBase,wireBaseAt,tensor,wireAddr,he,hz]

theorem concrete_fsep (k l : Fin R ⊕ Fin V) (hne : k ≠ l) :
    LineSeparated (fComp row w k) (fComp row w l) := by
  cases k with
  | inl r =>
    cases l with
    | inl s =>
      exact mask_sep (rr_sep (fun h => hne (congrArg Sum.inl h))) (row_mask r) (row_mask s)
    | inr v => exact mask_sep (rv_sep r v) (row_mask r) (var_mask v)
  | inr v =>
    cases l with
    | inl r => exact mask_sep (twoMasks_symm (rv_sep r v)) (var_mask v) (row_mask r)
    | inr u =>
      exact mask_sep (vv_sep (fun h => hne (congrArg Sum.inr h))) (var_mask v) (var_mask u)

theorem concrete_hsep (k l : Fin R × Fin 4) (hne : k ≠ l) :
    LineSeparated (hComp row w k) (hComp row w l) := by
  obtain ⟨r,j⟩ := k
  obtain ⟨s,i⟩ := l
  cases h₁ : row r j with
  | none =>
    intro a x t u
    exact Or.inl (by simp [hComp,occValue,h₁])
  | some va =>
    obtain ⟨v,b⟩ := va
    cases h₂ : row s i with
    | none =>
      intro a x t u
      exact Or.inr (by simp [hComp,occValue,h₂])
    | some vb =>
      obtain ⟨u,c⟩ := vb
      have hd : r ≠ s ∨ j ≠ i := by
        by_contra! h
        exact hne (Prod.ext h.1 h.2)
      exact mask_sep (hh_sep hd) (wire_mask r j v b h₁) (wire_mask s i u c h₂)

end Q4
