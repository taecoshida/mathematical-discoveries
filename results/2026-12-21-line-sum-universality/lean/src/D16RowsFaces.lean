import D16Rows
namespace GQ.SignedRows
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
variable {R V W : ℕ} (row : Rows R V W)
def Kept (u : Cube R V W 2) :=
  (∃ v, u = center v) ∨ ∃ i j t v b,
    u = node row i j t ∧ row i j = some (v,b) ∧ (t = 0 ∨ b = true)
def embedded (u : Cube R V W 2) : Cube R V W 3 := Fin.castSucc ∘ u
def first (v : Fin V) (i : Fin R) (j : Fin W) (b : Bool) :=
  link v i j (if b then 1 else 2)
inductive Deleted : Cube R V W 3 → Prop
  | absent (u) (h : ¬ Kept row u) : Deleted (embedded u)
  | tie (i j v b) (h : row i j = some (v,b)) : Deleted (first v i j b)
  | flip (i j v) (h : row i j = some (v,true)) : Deleted (vertical row i j)
  | law (i) : Deleted (slice i)
open Classical in
def mask (z : Cube R V W 3) : ℤ := if Deleted row z then 0 else 1
@[simp] theorem mask_zero (z) : mask row z = 0 ↔ Deleted row z := by simp [mask]
variable {G : Type} [AddCommGroup G] (a : Cube R V W 2 → G)
def Sparse := ∀ u, ¬ Kept row u → a u = 0
theorem member (u : Cube R V W 2) (z : Cube R V W 3) :
    u ∈ faceAnchors z ↔ Hits z u := mem_faceAnchors u z
theorem embedded_hits (u w : Cube R V W 2) : Hits (embedded u) w ↔ u = w := by
  simp only [Hits,embedded,Function.comp_apply,fixed,funext_iff]
theorem singleton_sum (u : Cube R V W 2) : faceSum a (embedded u) = a u := by
  have e : faceAnchors (embedded u) = {u} := by
    ext x; rw [member,embedded_hits,Finset.mem_singleton,eq_comm]
  rw [faceSum,e,Finset.sum_singleton]
theorem two_sum {z : Cube R V W 3} {x y} (h : Sparse row a)
    (hne : x ≠ y) (hx : Hits z x) (hy : Hits z y)
    (only : ∀ u, Kept row u → Hits z u → u = x ∨ u = y) :
    faceSum a z = a x + a y := by
  have e : ({x,y} : Finset _) ⊆ faceAnchors z := by
    intro u hu
    rw [member]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact hx
    · exact hy
  rw [faceSum,← Finset.sum_subset e (f:=a),Finset.sum_pair hne]
  intro u hu hnu
  apply h
  intro hk
  exact hnu (by simpa using only u hk ((member _ _).mp hu))
def tip (b : Bool) : Fin 2 := if b then 1 else 0
theorem first_sum (h : Sparse row a) {i j v b} (e : row i j = some (v,b)) :
    faceSum a (first v i j b) = a (center v) + a (node row i j (tip b)) := by
  unfold first
  apply two_sum row a h (cn row _ _ _ _)
  · rw [link_center]; cases b <;> simp [fits]
  · rw [link_node row e]; cases b <;> simp [fits,tip]
  · rintro u (⟨w,rfl⟩|⟨k,l,s,w,c,rfl,hw,hs⟩) hu
    · exact Or.inl (congrArg center ((link_center _ _ _ _ _).mp hu).1.symm)
    · obtain ⟨rfl,rfl,ht⟩ := (link_node row e _ _ _ _).mp hu
      rw [e] at hw
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hw)
      right
      have he : s = tip b := by
        cases b
        · exact hs.resolve_right (by decide)
        · exact ((fixed 1 s).mp ht).symm
      rw [he]
theorem vertical_sum (h : Sparse row a) (i j) :
    faceSum a (vertical row i j) = a (node row i j 1) + a (node row i j 0) := by
  apply two_sum row a h
  · simp [node_eq]
  · simp [vertical_node]
  · simp [vertical_node]
  · rintro u (⟨w,rfl⟩|⟨k,l,s,w,c,rfl,_,_⟩) hu
    · exact (vertical_center row _ _ _ hu).elim
    · obtain ⟨rfl,rfl⟩ := (vertical_node row _ _ _ _ _).mp hu
      have hh : s = 1 ∨ s = 0 := (by decide : ∀ t : Fin 2, t = 1 ∨ t = 0) s
      rcases hh with rfl|rfl <;> simp
theorem slice_sum (h : Sparse row a) (i) :
    faceSum a (slice i) = ∑ j, a (node row i j 0) := by
  let f := fun j => node row i j 0
  have hf : Function.Injective f := fun _ _ hh => ((node_eq row).mp hh).2.1
  have sub : Finset.univ.image f ⊆ faceAnchors (slice i) := by
    intro u hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
    rw [member,slice_node]
    exact ⟨rfl,rfl⟩
  rw [faceSum,← Finset.sum_subset sub (f:=a),Finset.sum_image hf.injOn]
  intro u hu hn
  rw [member] at hu
  apply h
  rintro (⟨v,rfl⟩|⟨k,l,s,w,c,rfl,_,_⟩)
  · exact slice_center _ _ hu
  · obtain ⟨rfl,rfl⟩ := (slice_node row _ _ _ _).mp hu
    exact hn (Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩)
end
end GQ.SignedRows
