import AxisColor

namespace AxisRank.Triples
open Label
variable {n : ℕ}
abbrev C := Fin 3

def dart (i j : Vertex n) : Label n :=
  if h : i = j then vertex i else arm ⟨(i,j),h⟩

@[simp] theorem dart_eq (i : Vertex n) : dart i i = vertex i := by simp [dart]
@[simp] theorem dart_arm (e : Edge n) : dart e.val.1 e.val.2 = arm e := by
  simp [dart,e.property]

def InE (i : Level n) (x : Label n) :=
  x = pair i false ∨ x = pair i true ∨ (i = 0 ∧ x = extra)

theorem inPair (i : Level n) (b : Bool) : InE i (pair i b) := by
  cases b <;> simp [InE]

theorem casesLabel (x : Label n) :
    (∃ i, InE i x) ∨ (∃ b, x = p b) ∨ ∃ i j, x = dart i j := by
  cases x with
  | extra => exact .inl ⟨0, by simp [InE]⟩
  | pair i b => exact .inl ⟨i, inPair i b⟩
  | p b => exact .inr (.inl ⟨b,rfl⟩)
  | vertex i => exact .inr (.inr ⟨i,i, by simp⟩)
  | arm e => exact .inr (.inr ⟨_,_, (dart_arm e).symm⟩)

def Two (a b c : C) := a = b ∨ a = c ∨ b = c
theorem missing (x y : C) : ∃ a : C, x ≠ a ∧ y ≠ a := by
  exact (by decide : ∀ x y : Fin 3, ∃ a : Fin 3, x ≠ a ∧ y ≠ a) x y
theorem Two.miss {x y z : C} (h : Two x y z) : ∃ a : C, x ≠ a ∧ y ≠ a ∧ z ≠ a := by
  rcases h with rfl|rfl|rfl
  · simpa using missing x z
  · obtain ⟨a,b,c⟩ := missing x y; exact ⟨a,b,c,b⟩
  · simpa using missing x y

structure Paint (n : ℕ) where
  e : Level n → Label n → C
  f : Bool → C
  v : Vertex n → C

namespace Paint
structure Ok (s : Paint n) : Prop where
  baseE : ∃ a : C, s.v none ≠ a ∧ ∀ x, InE 0 x → s.e 0 x ≠ a
  baseP : Two (s.v none) (s.f false) (s.f true)
  star : ∀ i b x, InE i x → b = false ∨ i = 0 → Two (s.v (some i)) (s.f b) (s.e i x)
  link : ∀ i : Fin n, Two (s.v (some i.castSucc))
    (s.e i.succ (pair i.succ false)) (s.e i.succ (pair i.succ true))

variable (s : Paint n) (w : Vertex n → Vertex n → Prop)
def flip (i j : Vertex n) : Prop :=
  (w i j ∨ w j i) ∧ (s.f false = s.v i ∨ s.f false = s.v j)

noncomputable def col : Label n → C := by
  classical
  exact fun
    | extra => s.e 0 extra
    | pair i b => s.e i (pair i b)
    | p b => s.f b
    | vertex i => s.v i
    | arm e => if s.flip w e.val.1 e.val.2 then s.v e.val.2 else s.v e.val.1

@[simp] theorem col_p (b : Bool) : s.col w (p b) = s.f b := rfl
theorem col_e {i : Level n} {x : Label n} (h : InE i x) : s.col w x = s.e i x := by
  rcases h with rfl | rfl | ⟨rfl,rfl⟩ <;> rfl

theorem col_dart (i j : Vertex n) : s.col w (dart i j) =
    @ite C (s.flip w i j) (Classical.propDecidable _) (s.v j) (s.v i) := by
  by_cases h : i = j
  · subst j; simp [col]
  · simp [dart,h,col]

theorem allowed (h : s.Ok) : Allowed (s.col w) := by
  classical
  have hf (e : Edge n) : s.flip w e.val.2 e.val.1 ↔ s.flip w e.val.1 e.val.2 := by
    simp [flip, or_comm]
  constructor
  · intro r
    cases r with
    | baseE =>
      obtain ⟨a, ha, hh⟩ := h.baseE
      refine ⟨a, ?_⟩
      simp [rowSet,col]
      exact ⟨ha,hh extra (by simp [InE]),hh _ (inPair 0 false), hh _ (inPair 0 true)⟩
    | baseP => simpa [rowSet,col] using h.baseP.miss
    | star i b => simpa [rowSet,col] using (h.star i false _ (inPair i b) (.inl rfl)).miss
    | starV b => simpa [rowSet,col] using (h.star 0 true _ (inPair 0 b) (.inr rfl)).miss
    | starExtra b => simpa [rowSet,col] using (h.star 0 b extra (by simp [InE]) (.inr rfl)).miss
    | link i => simpa [rowSet,col] using (h.link i).miss
    | spoke e =>
      have ht : Two (s.v e.val.1) (s.f false) (s.col w (arm e)) := by
        simp only [col, Two]
        split
        · rename_i he
          rcases he.2 with h1|h1
          · exact .inl h1.symm
          · exact .inr (.inr h1)
        · exact .inr (.inl rfl)
      simpa [rowSet,col] using ht.miss
  · intro e
    by_cases ht : s.flip w e.val.1 e.val.2
    · right; simpa [reverse,col,hf e,ht] using ht.2
    · left; simp [reverse,col,hf e,ht]

end Paint

def Good (x y z : Label n) : Prop :=
  x ≠ y → x ≠ z → y ≠ z → ¬Prescribed x y z → ∃ c, Allowed c ∧ Rainbow c x y z

variable {x y z : Label n}
theorem Good.left (h : Good x y z) : Good y x z := by
  intro a b d hp
  obtain ⟨c,hc,p,q,r⟩ := h (Ne.symm a) d b (by
    intro h'; apply hp; rcases h' with ⟨r,hx,hy,hz⟩|⟨e,hx,hy,hz⟩
    · exact .inl ⟨r,hy,hx,hz⟩
    · exact .inr ⟨e,hy,hx,hz⟩)
  exact ⟨c,hc,p.symm,r,q⟩
theorem Good.right (h : Good x y z) : Good x z y := by
  intro a b d hp
  obtain ⟨c,hc,p,q,r⟩ := h b a d.symm (by
    intro h'; apply hp; rcases h' with ⟨r,hx,hy,hz⟩|⟨e,hx,hy,hz⟩
    · exact .inl ⟨r,hx,hz,hy⟩
    · exact .inr ⟨e,hx,hz,hy⟩)
  exact ⟨c,hc,q,p,r.symm⟩

end AxisRank.Triples
