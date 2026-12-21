import AxisSums
import BoxMasks

/-! Classification of active label sets for the ternary construction.
The abstract classification uses only prescribed triples and simultaneous
activity of a pair of vertices iff both opposite arms are active. -/

namespace AxisRank
set_option grind.warning false
open Label
variable {n : ℕ}

/-- Every three distinct members belong to a common row or a common square. -/
def PrescribedTriples (A : Finset (Label n)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z → Prescribed x y z

/-- Both endpoints survive exactly when both arms survive. -/
def SquareClosed (A : Finset (Label n)) : Prop :=
  ∀ e : Edge n, (vertex e.val.1 ∈ A ∧ vertex e.val.2 ∈ A) ↔
      (arm e ∈ A ∧ arm (reverse e) ∈ A)

/-- Distinct vertices on the same square determine that square. -/
private theorem sameSquare {e f : Edge n} (hx : vertex e.val.1 ∈ squareSet f)
    (hy : vertex e.val.2 ∈ squareSet f) : squareSet f = squareSet e := by
  rcases e with ⟨⟨i,j⟩,h⟩
  rcases f with ⟨⟨k,l⟩,g⟩
  change i ≠ j at h
  simp [squareSet] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  all_goals first | contradiction | rfl | (ext x; simp [squareSet, reverse]; tauto)

private theorem rowUniqueVertex {i j : Vertex n} {r : Row n}
    (hi : vertex i ∈ rowSet r) (hj : vertex j ∈ rowSet r) : i = j := by
  cases r <;> simp [rowSet] at hi hj <;> exact hi.trans hj.symm

variable {A : Finset (Label n)}

theorem fullSquare (ht : PrescribedTriples A) (hc : SquareClosed A) (e : Edge n)
    (hi : vertex e.val.1 ∈ A) (hj : vertex e.val.2 ∈ A) :
    (A : Set (Label n)) = squareSet e := by
  apply Set.Subset.antisymm
  · intro z hz
    by_cases h : vertex e.val.1 = z
    · simp [← h, squareSet]
    by_cases k : vertex e.val.2 = z
    · simp [← k, squareSet]
    have d : vertex e.val.1 ≠ vertex e.val.2 := fun h => e.property (vertex.inj h)
    rcases ht _ hi _ hj _ hz d h k with ⟨r,hr,hr',_⟩ | ⟨f,hf,hf',hf''⟩
    · exact (e.property (rowUniqueVertex hr hr')).elim
    · rwa [← sameSquare (e := e) hf hf']
  · obtain ⟨ha,hb⟩ := (hc e).mp ⟨hi,hj⟩
    intro z hz
    simp [squareSet] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption

private theorem threeSquare {x y z : Label n} {e : Edge n}
    (hx : x ∈ squareSet e) (hy : y ∈ squareSet e) (hz : z ∈ squareSet e)
    (d : x ≠ y) (f : x ≠ z) (g : y ≠ z)
    (ax : x ∈ A) (ay : y ∈ A) (az : z ∈ A) (hc : SquareClosed A) :
    vertex e.val.1 ∈ A ∧ vertex e.val.2 ∈ A := by
  have h := (hc e).mpr
  simp only [squareSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
  grind

private theorem threePositiveRow {x y z : Label n} {r : Row n}
    (hx : x ∈ rowSet r) (hy : y ∈ rowSet r) (hz : z ∈ rowSet r)
    (d : x ≠ y) (f : x ≠ z) (g : y ≠ z)
    (px : positive x) (py : positive y) (pz : positive z) : r = .baseE := by
  unfold positive at *
  cases r <;> simp only [rowSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz <;> grind

private theorem baseAnchor {x y z : Label n}
    (hx : x ∈ rowSet .baseE) (hy : y ∈ rowSet .baseE) (hz : z ∈ rowSet .baseE)
    (d : x ≠ y) (f : x ≠ z) (g : y ≠ z)
    (px : positive x) (py : positive y) (pz : positive z)
    (ax : x ∈ A) (ay : y ∈ A) (az : z ∈ A) :
    extra ∈ A ∧ pair 0 false ∈ A := by
  simp only [rowSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
  unfold positive at *
  grind

private theorem baseOfAnchor (ht : PrescribedTriples A)
    (he : extra ∈ A) (hp : pair 0 false ∈ A) : (A : Set (Label n)) ⊆ rowSet .baseE := by
  intro z hz
  by_cases h : extra = z
  · simp [rowSet, ← h]
  by_cases k : pair 0 false = z
  · simp [rowSet, ← k]
  rcases ht _ he _ hp _ hz (by simp) h k with ⟨r,hr,hr',hr''⟩ | ⟨e,hf,_⟩
  · cases r <;> simp [rowSet] at hr hr'; exact hr''
  · simp [squareSet] at hf

private theorem rowOfThree (hcard : A.card = 3) (r : Row n) (hr : r ≠ .baseE)
    (h : (A : Set (Label n)) ⊆ rowSet r) : (A : Set (Label n)) = rowSet r := by
  classical
  have three (x y z : Label n) (h : (A : Set (Label n)) ⊆ {x,y,z}) :
      (A : Set (Label n)) = {x,y,z} := by
    have hs : A ⊆ {x,y,z} := by intro w hw; simpa using h hw
    have hc : ({x,y,z} : Finset (Label n)).card ≤ A.card := by
      rw [hcard]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    rw [Finset.eq_of_subset_of_card_le hs hc]
    simp
  cases r with
  | baseE => contradiction
  | _ => exact three _ _ _ h

/-- Complete classification up to the small sets. The pair case records that
at least one member is positive, including when that member is an arm. -/
inductive ActiveShape (A : Finset (Label n)) : Prop
  | small (hc : A.card ≤ 2) (hn : ∀ i j, vertex i ∈ A → vertex j ∈ A → i = j)
  | row (r : Row n) (hr : (A : Set (Label n)) = rowSet r)
  | base (hb : (A : Set (Label n)) ⊆ rowSet .baseE)
  | square (e : Edge n) (hs : (A : Set (Label n)) = squareSet e)

theorem classify_active (ht : PrescribedTriples A) (hc : SquareClosed A) : ActiveShape A := by
  classical
  by_cases h : ∃ e : Edge n, vertex e.val.1 ∈ A ∧ vertex e.val.2 ∈ A
  · obtain ⟨e,hi,hj⟩ := h
    exact .square e (fullSquare ht hc e hi hj)
  have hn : ∀ i j, vertex i ∈ A → vertex j ∈ A → i = j :=
    fun i j hi hj => by_contra fun d => h ⟨⟨(i,j),d⟩,hi,hj⟩
  have hrow : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
      ∃ r, x ∈ rowSet r ∧ y ∈ rowSet r ∧ z ∈ rowSet r := by
    intro x ax y ay z az d f g
    rcases ht x ax y ay z az d f g with hr | ⟨e,hx,hy,hz⟩
    · exact hr
    · exact (h ⟨e,threeSquare hx hy hz d f g ax ay az hc⟩).elim
  by_cases hs : A.card ≤ 2
  · exact .small hs hn
  by_cases h3 : A.card = 3
  · obtain ⟨x,y,z,d,f,g,he⟩ := Finset.card_eq_three.mp h3
    obtain ⟨r,hx,hy,hz⟩ := hrow x (by simp [he]) y (by simp [he]) z (by simp [he]) d f g
    have hsub : (A : Set (Label n)) ⊆ rowSet r := by
      rw [he]
      intro w hw
      simp at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    by_cases hr : r = .baseE
    · exact .base (hr ▸ hsub)
    · exact .row r (rowOfThree h3 r hr hsub)
  have hneg : (A.filter fun x => ¬positive x).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨ax,px⟩ := Finset.mem_filter.mp hx
    obtain ⟨ay,py⟩ := Finset.mem_filter.mp hy
    unfold positive at px py
    push Not at px py
    obtain ⟨i,rfl⟩ := px
    obtain ⟨j,rfl⟩ := py
    exact congrArg vertex (hn i j ax ay)
  have hpos : 2 < (A.filter positive).card := by
    have := Finset.card_filter_add_card_filter_not (s := A) positive
    omega
  obtain ⟨x,hx,y,hy,z,hz,d,f,g⟩ := Finset.two_lt_card.mp hpos
  obtain ⟨ax,px⟩ := Finset.mem_filter.mp hx
  obtain ⟨ay,py⟩ := Finset.mem_filter.mp hy
  obtain ⟨az,pz⟩ := Finset.mem_filter.mp hz
  obtain ⟨r,hx,hy,hz⟩ := hrow x ax y ay z az d f g
  obtain rfl := threePositiveRow hx hy hz d f g px py pz
  obtain ⟨he,hp⟩ := baseAnchor hx hy hz d f g px py pz ax ay az
  exact .base (baseOfAnchor ht he hp)

private theorem baseOverlap (hb : (A : Set (Label n)) ⊆ rowSet .baseE) :
    Overlap n (∑ x ∈ A, weight n ℤ x) := by
  classical
  let D := A.erase (vertex none)
  have hD : D ⊆ {extra, pair 0 false, pair 0 true} := by
    intro x hx
    obtain ⟨hne,ha⟩ := Finset.mem_erase.mp hx
    simpa [rowSet,hne] using hb ha
  have hcard : D.card < 4 := by
    have h := Finset.card_le_card hD
    simpa using Nat.lt_succ_of_le h
  let a : Fin 4 := ⟨D.card,hcard⟩
  have hs : (∑ x ∈ D, weight n ℤ x) = (a.val : ℤ) * 2^(n+1) := by
    calc
      _ = ∑ _x ∈ D, (2:ℤ)^(n+1) := by
        apply Finset.sum_congr rfl
        intro x hx
        have he := hD hx
        simp at he
        rcases he with rfl | rfl | rfl <;> simp [weight,pow_succ] <;> ring
      _ = _ := by simp [a]
  by_cases hv : vertex none ∈ A
  · rw [← Finset.add_sum_erase A _ hv, (extremes n).2, hs]
    convert Overlap.base (n := n) a true using 1
    simp [baseValue]
    ring
  · have hd : D = A := Finset.erase_eq_of_notMem hv
    rw [hd] at hs
    rw [hs]
    simpa [baseValue] using Overlap.base (n := n) a false

private theorem smallOverlap (hc : A.card ≤ 2)
    (hn : ∀ i j, vertex i ∈ A → vertex j ∈ A → i = j) :
    Overlap n (∑ x ∈ A, weight n ℤ x) := by
  classical
  rcases (show A.card = 0 ∨ A.card = 1 ∨ A.card = 2 by omega) with h | h | h
  · rw [Finset.card_eq_zero.mp h, Finset.sum_empty]
    exact .zero
  · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp h
    rw [Finset.sum_singleton]
    exact .single x
  · obtain ⟨x,y,d,rfl⟩ := Finset.card_eq_two.mp h
    rw [Finset.sum_pair d]
    by_cases px : positive x
    · by_cases py : positive y
      · exact .both x y px py
      · unfold positive at py
        push Not at py
        obtain ⟨i,rfl⟩ := py
        exact .mixed x px i
    · unfold positive at px
      push Not at px
      obtain ⟨i,rfl⟩ := px
      rw [add_comm]
      apply Overlap.mixed
      intro j he
      subst y
      exact d (congrArg vertex (hn i j (by simp) (by simp)))

theorem ActiveShape.overlap (h : ActiveShape A) :
    Overlap n (∑ x ∈ A, weight n ℤ x) := by
  cases h with
  | small hc hn => exact smallOverlap hc hn
  | row r hr => rw [rowSet_sum _ r A hr]; exact .row r
  | base hb => exact baseOverlap hb
  | square e hs => rw [squareSet_sum _ e A hs]; exact .square e

theorem overlap_of_prescribed (ht : PrescribedTriples A) (hc : SquareClosed A) :
    Overlap n (∑ x ∈ A, weight n ℤ x) :=
  (classify_active ht hc).overlap

variable {B : Type*} [Fintype B] (color : Label n → B → Fin 3)

/-- Swapping arms preserves the pair of endpoint colors in every block.
No mask size hypothesis is needed for this part. -/
theorem active_squareClosed (ha : ∀ b, Allowed (fun x => color x b))
    (S : B → Finset (Fin 3)) : SquareClosed (LRBox.active color S) := by
  intro e
  simp only [LRBox.active, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← forall_and, ← forall_and]
  apply forall_congr'
  intro b
  rcases (ha b).2 e with ⟨h,k⟩ | ⟨h,k,_⟩
  all_goals dsimp only at h k
  · rw [h,k]
  · rw [h,k,and_comm]

theorem active_prescribedTriples
    (hs : ∀ x y z : Label n, x ≠ y → x ≠ z → y ≠ z → ¬Prescribed x y z →
      ∃ b, Rainbow (fun l => color l b) x y z)
    (S : B → Finset (Fin 3)) (hS : ∀ b, (S b).card ≤ 2) :
    PrescribedTriples (LRBox.active color S) := by
  intro x hx y hy z hz d f g
  by_contra hp
  obtain ⟨b,hxy,hxz,hyz⟩ := hs x y z d f g hp
  apply Nat.not_lt_of_ge (hS b)
  exact Finset.two_lt_card.mpr ⟨color x b, (Finset.mem_filter.mp hx).2 b,
    color y b, (Finset.mem_filter.mp hy).2 b, color z b, (Finset.mem_filter.mp hz).2 b,
    hxy,hxz,hyz⟩

/-- Discharges the overlap hypothesis of TernaryAssembly.encoded_profile. -/
theorem active_overlap (ha : ∀ b, Allowed (fun x => color x b))
    (hs : ∀ x y z : Label n, x ≠ y → x ≠ z → y ≠ z → ¬Prescribed x y z →
      ∃ b, Rainbow (fun l => color l b) x y z)
    (S : B → Finset (Fin 3)) (hS : ∀ b, (S b).card ≤ 2) :
    Overlap n (∑ l ∈ LRBox.active color S, weight n ℤ l) :=
  overlap_of_prescribed (active_prescribedTriples color hs S hS)
    (active_squareClosed color ha S)

#print axioms fullSquare
#print axioms classify_active
#print axioms ActiveShape.overlap
#print axioms overlap_of_prescribed
#print axioms active_squareClosed
#print axioms active_prescribedTriples
#print axioms active_overlap
end AxisRank
