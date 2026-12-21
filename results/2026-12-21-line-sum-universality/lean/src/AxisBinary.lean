import AxisSums
import CircuitCriterion

/-! Binary witnesses for every row exclusion and every distinct pair of labels.
An optional edge selects a single unordered arm pair to exchange. -/
namespace AxisRank
open Label
variable {n : ℕ}

abbrev Colors (n : ℕ) := {c : Label n → Fin 3 // Allowed c}

noncomputable instance colorsFintype (n : ℕ) : Fintype (Colors n) := by
  classical
  unfold Colors
  infer_instance

def allColor (n : ℕ) (l : Label n) (c : Colors n) : Fin 3 := c.val l

namespace Binary
open scoped Classical

def flipAt (w : Option (Edge n)) (e : Edge n) : Prop :=
  w = some e ∨ w = some (reverse e)

noncomputable def project (w : Option (Edge n)) : Label n → Label n
  | arm e => if flipAt w e then vertex e.val.2 else vertex e.val.1
  | l => l

noncomputable def mark (w : Option (Edge n)) (t l : Label n) : Fin 3 :=
  if project w l = t then 1 else 0

theorem mark_binary (w : Option (Edge n)) (t l : Label n) :
    mark w t l = 0 ∨ mark w t l = 1 := by
  unfold mark
  split <;> simp

theorem mark_allowed (w : Option (Edge n)) (t : Label n) : Allowed (mark w t) := by
  constructor
  · intro r
    refine ⟨2, ?_⟩
    intro l _
    rcases mark_binary w t l with h | h <;> rw [h] <;> decide
  intro e
  have hr : flipAt w (reverse e) ↔ flipAt w e := or_comm
  by_cases h : flipAt w e
  · have h₁ : mark w t (arm e) = mark w t (vertex e.val.2) := by
      simp [mark, project, h]; split <;> simp_all
    have h₂ : mark w t (arm (reverse e)) = mark w t (vertex e.val.1) := by
      simp [mark, project, hr, h, show (reverse e).val.2 = e.val.1 from rfl]; split <;> simp_all
    by_cases he : mark w t (vertex e.val.1) = mark w t (vertex e.val.2)
    · exact Or.inl ⟨h₁.trans he.symm, h₂.trans he⟩
    refine Or.inr ⟨h₁, h₂, ?_⟩
    rcases mark_binary w t (vertex e.val.1) with h₃ | h₃ <;>
      rcases mark_binary w t (vertex e.val.2) with h₄ | h₄ <;>
      rcases mark_binary w t (p false) with h₅ | h₅ <;> simp_all
  · left
    simp [mark, project, hr, h, show (reverse e).val.1 = e.val.2 from rfl]; constructor <;> split <;> simp_all

@[simp] theorem project_default_arm (e : Edge n) :
    project none (arm e) = vertex e.val.1 := by simp [project, flipAt]

@[simp] theorem project_swapped_arm (e : Edge n) :
    project (some e) (arm e) = vertex e.val.2 := by simp [project, flipAt]

theorem project_unchanged (e : Edge n) (l : Label n)
    (h : l ≠ arm e) (hr : l ≠ arm (reverse e)) :
    project (some e) l = project none l := by
  cases l with
  | arm f =>
    have h₁ : e ≠ f := fun h₁ => h (congrArg arm h₁.symm)
    have h₂ : e ≠ reverse f := fun h₂ => hr (congrArg arm (congrArg reverse h₂.symm))
    simp [project, flipAt, h₁, h₂]
  | _ => rfl


private theorem recover_arm (e : Edge n) (l : Label n)
    (h : ∀ w, project w l = project w (arm e)) : l = arm e := by
  by_contra hne
  have h₀ : project none l = vertex e.val.1 := (h none).trans (project_default_arm _)
  have hr : l ≠ arm (reverse e) := by
    intro hh
    rw [hh, project_default_arm] at h₀
    exact e.property (vertex.inj h₀.symm)
  have hh := (h (some e)).trans (project_swapped_arm _)
  rw [project_unchanged e l hne hr, h₀] at hh
  exact e.property (vertex.inj hh)

theorem project_separates (x y : Label n) (hne : x ≠ y) :
    ∃ w, project w x ≠ project w y := by
  by_contra! h
  apply hne
  by_cases hx : ∃ e, x = arm e
  · obtain ⟨e,rfl⟩ := hx
    exact (recover_arm e y (fun w => (h w).symm)).symm
  by_cases hy : ∃ e, y = arm e
  · obtain ⟨e,rfl⟩ := hy
    exact recover_arm e x h
  have fixed (l : Label n) (hl : ¬∃ e, l = arm e) : project none l = l := by
    cases l with
    | arm e => exact (hl ⟨e,rfl⟩).elim
    | _ => rfl
  exact (fixed x hx).symm.trans ((h none).trans (fixed y hy))

theorem row_closed (r : Row n) : ∀ l ∈ rowSet r, project none l ∈ rowSet r := by
  cases r <;> simp [rowSet, project, flipAt]

theorem row_unique_vertex (r : Row n) (i j : Vertex n)
    (hi : vertex i ∈ rowSet r) (hj : vertex j ∈ rowSet r) : i = j := by
  cases r <;> simp [rowSet] at hi hj <;> exact hi.trans hj.symm

theorem project_excludes (r : Row n) (x : Label n) (hx : x ∉ rowSet r) :
    ∃ w, ∀ l ∈ rowSet r, project w l ≠ project w x := by
  by_cases hx' : project none x ∈ rowSet r
  · obtain ⟨e,rfl⟩ : ∃ e, x = arm e := by
      cases x with
      | arm e => exact ⟨e,rfl⟩
      | _ => exact (hx hx').elim
    rw [project_default_arm] at hx'
    have head : vertex e.val.2 ∉ rowSet r := fun hh =>
      e.property (row_unique_vertex r _ _ hx' hh)
    refine ⟨some e, ?_⟩
    intro l hl
    have hr : l ≠ arm (reverse e) := by
      intro hh
      subst l
      have hk := row_closed r _ hl
      rw [project_default_arm] at hk
      exact head hk
    rw [project_unchanged e l (fun h => hx (h ▸ hl)) hr, project_swapped_arm]
    exact fun h => head (h ▸ row_closed r _ hl)
  · exact ⟨none, fun l hl h => hx' (h ▸ row_closed r _ hl)⟩

end Binary

open Binary
variable {B : Type*}

/-- A sufficient set of binary coordinates for row and singleton isolation. -/
def CoversBinary (color : Label n → B → Fin 3) : Prop :=
  ∀ w t, ∃ b, ∀ l, color l b = mark w t l

theorem allColor_binary (n : ℕ) : CoversBinary (allColor n) :=
  fun w t => ⟨⟨mark w t, mark_allowed w t⟩, fun _ => rfl⟩

theorem injective_of_binary {color : Label n → B → Fin 3} (hb : CoversBinary color) :
    Function.Injective color := by
  intro x y h
  by_contra hne
  obtain ⟨w, hw⟩ := project_separates x y hne
  obtain ⟨b, he⟩ := hb w (project w y)
  have heq := congrFun h b
  rw [he, he, mark, ite_eq_right hw, mark, ite_eq_left rfl] at heq
  exact absurd heq (by decide)

theorem allColor_injective (n : ℕ) : Function.Injective (allColor n) :=
  injective_of_binary (allColor_binary n)

variable [Fintype B]

/-- Allow precisely the colors attained on the desired row in each coordinate. -/
theorem row_isolation {color : Label n → B → Fin 3} (hb : CoversBinary color)
    (ha : ∀ b, Allowed (fun l => color l b)) (r : Row n) :
    ∃ S : B → Finset (Fin 3), (∀ b, (S b).card ≤ 2) ∧
      (LRBox.active color S : Set (Label n)) = rowSet r := by
  classical
  let S := fun b => Finset.univ.filter (fun i => ∃ l ∈ rowSet r, color l b = i)
  have hS (b : B) (i : Fin 3) : i ∈ S b ↔ ∃ l ∈ rowSet r, color l b = i := by
    simp [S]
  refine ⟨S, ?_, ?_⟩
  · intro b
    obtain ⟨a,ha'⟩ := (ha b).1 r
    have hs : S b ⊂ Finset.univ := by
      apply (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
      refine ⟨a, Finset.mem_univ _, ?_⟩
      intro h
      obtain ⟨l,hl,he⟩ := (hS b a).mp h
      exact ha' l hl he
    have h := Finset.card_lt_card hs
    rw [Finset.card_fin] at h
    omega
  · ext x
    simp only [Finset.mem_coe, LRBox.active, Finset.mem_filter, Finset.mem_univ,
      true_and, hS]
    constructor
    · intro hx
      by_contra hn
      obtain ⟨w,hw⟩ := project_excludes r x hn
      obtain ⟨b,he⟩ := hb w (project w x)
      obtain ⟨l,hl,heq⟩ := hx b
      rw [he, he, mark, ite_eq_right (hw l hl), mark, ite_eq_left rfl] at heq
      exact absurd heq (by decide)
    · exact fun hx _ => ⟨x,hx,rfl⟩

theorem rows_of_binary {color : Label n → B → Fin 3} (hb : CoversBinary color)
    (ha : ∀ b, Allowed (fun l => color l b)) : TernaryAssembly.RealizesRows n color := by
  intro r
  obtain ⟨S,hS,he⟩ := row_isolation hb ha r
  exact ⟨S,hS,fun z => (rowSet_sum z r _ he).symm⟩

theorem allColor_rows (n : ℕ) : TernaryAssembly.RealizesRows n (allColor n) :=
  rows_of_binary (allColor_binary n) (fun c => c.property)

#print axioms Binary.mark_allowed
#print axioms Binary.project_separates
#print axioms Binary.project_excludes
#print axioms injective_of_binary
#print axioms row_isolation
#print axioms allColor_injective
#print axioms allColor_rows
end AxisRank
