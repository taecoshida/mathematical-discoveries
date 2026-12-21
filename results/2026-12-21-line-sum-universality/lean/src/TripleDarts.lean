import TriplePos

/-! Separating three vertices or arms. A loop represents its vertex. -/
namespace AxisRank.Triples
open Label Paint
variable {n : ℕ}

def constPaint (t : C) (f : Vertex n → C) : Paint n := ⟨fun _ _ => t, fun _ => t, f⟩

theorem constPaint_ok (t : C) (f : Vertex n → C) : (constPaint t f).Ok := by
  constructor
  · obtain ⟨a,h,g⟩ := missing (f none) t
    exact ⟨a,h,fun _ _ => g⟩
  · exact .inr (.inr rfl)
  · intros; exact .inr (.inr rfl)
  · intros; exact .inr (.inr rfl)

/-- Distinct tails are separated without any swaps. -/
private theorem distinctTails (i j a b k l : Vertex n) (dia : i ≠ a)
    (dik : i ≠ k) (dak : a ≠ k) : Good (dart i j) (dart a b) (dart k l) := by
  intro _ _ _ _
  let f (v : Vertex n) : C := if v = a then 1 else if v = k then 2 else 0
  refine ⟨_, allowed _ noSwap (constPaint_ok 0 f), ?_⟩
  simp [Rainbow, col_dart, Paint.flip, noSwap, constPaint, f, dia, dik, Ne.symm dak]

/-- With common tail i, swap all its arms. The three heads, including a
possible loop, are distinct. Choosing u's color to be f i permits each swap. -/
private theorem commonTail (i j b l : Vertex n) :
    Good (dart i j) (dart i b) (dart i l) := by
  intro h₁ h₂ h₃ _
  have hjb : j ≠ b := fun h => h₁ (congrArg (dart i) h)
  have hjl : j ≠ l := fun h => h₂ (congrArg (dart i) h)
  have hbl : b ≠ l := fun h => h₃ (congrArg (dart i) h)
  let f (v : Vertex n) : C := if v = b then 1 else if v = l then 2 else 0
  refine ⟨_, allowed _ (swapAt i) (constPaint_ok (f i) f), ?_⟩
  simp [Rainbow, col_dart, Paint.flip, swapAt, constPaint, f, hjb, hjl, Ne.symm hbl]

/-- The first arm reaches a third vertex. Swap only that unordered pair. -/
private theorem outsideHead (i j b k l : Vertex n) (dik : i ≠ k)
    (dji : j ≠ i) (djk : j ≠ k) : Good (dart i j) (dart i b) (dart k l) := by
  intro h _ _ _
  have dbj : b ≠ j := fun h' => h (congrArg (dart i) h'.symm)
  let f (v : Vertex n) : C := if v = j then 2 else if v = k then 1 else 0
  let w (x y : Vertex n) : Prop := x = i ∧ y = j
  refine ⟨_, allowed _ w (constPaint_ok 0 f), ?_⟩
  simp [Rainbow, col_dart, Paint.flip, w, constPaint, f, dbj, dik, Ne.symm dik,
    Ne.symm dji, Ne.symm djk]

/-- With a vertex and the arm to the other tail, the third label either
completes a prescribed triple or goes to a third vertex. In the latter case
the two consecutive arms can both be swapped at their common endpoint. -/
private theorem chainDarts (i k l : Vertex n) (dik : i ≠ k) :
    Good (dart i i) (dart i k) (dart k l) := by
  intro _ _ _ hp
  have hout : l ≠ i ∧ l ≠ k := by
    constructor <;> intro he <;> subst l <;> apply hp <;> right <;>
      refine ⟨⟨(i,k),dik⟩, ?_⟩ <;> simp [squareSet, reverse, dart, dik, Ne.symm dik]
  let f (v : Vertex n) : C := if v = i then 0 else if v = k then 1 else 2
  refine ⟨_, allowed _ (swapAt k) (constPaint_ok 1 f), ?_⟩
  simp only [Rainbow, col_dart]
  simp [Paint.flip, swapAt, constPaint, f, Ne.symm dik, hout.1, hout.2]

private theorem twoTails (i j b k l : Vertex n) (dik : i ≠ k) :
    Good (dart i j) (dart i b) (dart k l) := by
  by_cases hj : j = i ∨ j = k
  · by_cases hb : b = i ∨ b = k
    · rcases hj with rfl | rfl <;> rcases hb with rfl | rfl
      · exact fun h => False.elim (h rfl)
      · exact chainDarts _ _ _ dik
      · exact (chainDarts _ _ _ dik).left
      · exact fun h => False.elim (h rfl)
    · exact (outsideHead i b j k l dik (fun h => hb (.inl h)) (fun h => hb (.inr h))).left
  · exact outsideHead i j b k l dik (fun h => hj (.inl h)) (fun h => hj (.inr h))

theorem ddd (i j a b k l : Vertex n) :
    Good (dart i j) (dart a b) (dart k l) := by
  by_cases dia : i = a
  · subst a
    by_cases dik : i = k
    · subst k; exact commonTail i j b l
    · exact twoTails i j b k l dik
  by_cases dik : i = k
  · subst k; exact (twoTails i j l a b dia).right
  by_cases dak : a = k
  · subst k; exact (twoTails a b l i j (Ne.symm dia)).right.left
  exact distinctTails i j a b k l dia dik dak

#print axioms constPaint_ok
#print axioms ddd
end AxisRank.Triples
