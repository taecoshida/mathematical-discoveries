import PeriodBoundary

/- General weighted integer distance graphs.
   Costs are abstract ordered additive commutative monoids; the edge weights
   are assumed nonnegative.  The proof does not use discreteness of costs.
   This is independent of Mathlib's algebraic hierarchy. -/
namespace PeriodWeighted
open PeriodBoundary (Interval bounded_max positive_min)

class Cost (C : Type u) where
  zero : C
  add : C → C → C
  le : C → C → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_le_add : ∀ {a b c d}, le a b → le c d → le (add a c) (add b d)

local notation "𝟘" => Cost.zero
local infixl:65 " ⊕ " => Cost.add
local infix:50 " ≼ " => Cost.le

instance : Cost Nat where
  zero := 0
  add := Nat.add
  le := Nat.le
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  add_le_add := Nat.add_le_add

instance : Cost Int where
  zero := 0
  add := Int.add
  le := Int.le
  le_refl := Int.le_refl
  le_trans := Int.le_trans
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  add_le_add := Int.add_le_add

instance : Cost Rat where
  zero := 0
  add := HAdd.hAdd
  le := LE.le
  le_refl := fun _ => Rat.le_refl
  le_trans := Rat.le_trans
  zero_add := Rat.zero_add
  add_zero := Rat.add_zero
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  add_le_add := fun {_a b c _d} h1 h2 =>
    Rat.le_trans ((Rat.add_le_add_right (c:=c)).mpr h1)
      ((Rat.add_le_add_left (c:=b)).mpr h2)

variable {C : Type u} [Cost C]

def Nonnegative (S : Int → Prop) (w : Int → C) : Prop :=
  ∀ s : Int, 0 < s → S s → 𝟘 ≼ w s

def Edge (S : Int → Prop) (w : Int → C) (a b : Int) (c : C) : Prop :=
  (a < b ∧ S (b-a) ∧ c = w (b-a)) ∨
  (b < a ∧ S (a-b) ∧ c = w (a-b))

inductive Walk (S : Int → Prop) (w : Int → C) (V : Int → Prop) :
    Int → Int → Nat → C → Prop where
  | nil (a : Int) (ha : V a) : Walk S w V a a 0 𝟘
  | cons {a b z : Int} {k : Nat} {c d : C}
      (ha : V a) (he : Edge S w a b c)
      (rest : Walk S w V b z k d) : Walk S w V a z (k+1) (c ⊕ d)

omit [Cost C] in
theorem edge_symm {S : Int → Prop} {w : Int → C} {a b : Int} {c : C}
    (h : Edge S w a b c) : Edge S w b a c := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

omit [Cost C] in
theorem edge_no_loop {S : Int → Prop} {w : Int → C} {a : Int} {c : C} :
    ¬ Edge S w a a c := by
  rintro (⟨h,_,_⟩ | ⟨h,_,_⟩) <;> omega

theorem walk_start {S V : Int → Prop} {w : Int → C} {a b : Int}
    {k : Nat} {c : C} (h : Walk S w V a b k c) : V a := by
  cases h with
  | nil _ ha => exact ha
  | cons ha _ _ => exact ha

theorem walk_append {S V : Int → Prop} {w : Int → C} {a b z : Int}
    {k l : Nat} {c d : C}
    (h : Walk S w V a b k c) (h' : Walk S w V b z l d) :
    Walk S w V a z (k+l) (c ⊕ d) := by
  induction h with
  | nil _ _ => simpa only [Nat.zero_add, Cost.zero_add] using h'
  | @cons a b x k c d ha he rest ih =>
    have h := Walk.cons ha he (ih h')
    have e : k+l+1 = (k+1)+l := by omega
    rw [e, ← Cost.add_assoc] at h
    exact h

theorem walk_mono {S V W : Int → Prop} {w : Int → C} {a b : Int}
    {k : Nat} {c : C} (hm : ∀ x, V x → W x)
    (h : Walk S w V a b k c) : Walk S w W a b k c := by
  induction h with
  | nil a ha => exact .nil a (hm a ha)
  | cons ha he _ ih => exact .cons (hm _ ha) he ih

theorem walk_reverse {S V : Int → Prop} {w : Int → C} {a b : Int}
    {k : Nat} {c : C} (h : Walk S w V a b k c) :
    Walk S w V b a k c := by
  induction h with
  | nil a ha => exact .nil a ha
  | @cons a b z k c d ha he rest ih =>
    have one : Walk S w V b a 1 c := by
      have r := Walk.cons (walk_start rest) (edge_symm he) (Walk.nil (S:=S) (w:=w) a ha)
      rwa [Cost.add_zero] at r
    have r := walk_append ih one
    rw [Cost.add_comm d c] at r
    exact r

theorem walk_map {S V W : Int → Prop} {w : Int → C} {f : Int → Int}
    {a b : Int} {k : Nat} {c : C}
    (hv : ∀ x, V x → W (f x))
    (he : ∀ i j c, Edge S w i j c → Edge S w (f i) (f j) c)
    (walk : Walk S w V a b k c) : Walk S w W (f a) (f b) k c := by
  induction walk with
  | nil a ha => exact .nil (f a) (hv a ha)
  | cons ha hstep _ ih => exact .cons (hv _ ha) (he _ _ _ hstep) ih

def LocalGood (S : Int → Prop) (w : Int → C) (V : Int → Prop) (z : Int) : Prop :=
  ∀ a b : Int, ∀ ca cb : C, V a → V b →
    Edge S w a z ca → Edge S w z b cb →
    ∃ k : Nat, ∃ c : C, c ≼ ca ⊕ cb ∧ Walk S w V a b k c

-- Remove a vertex from a weighted walk without increasing its cost.
theorem erase_vertex {S V : Int → Prop} {w : Int → C} {z a b : Int}
    {k : Nat} {c : C} (hz : ¬ V z) (hg : LocalGood S w V z)
    (walk : Walk S w (fun x => V x ∨ x = z) a b k c)
    (ha : V a) (hb : V b) :
    ∃ l : Nat, ∃ d : C, d ≼ c ∧ Walk S w V a b l d := by
  induction k using Nat.strongRecOn generalizing a b c with
  | ind k ih =>
    cases walk with
    | nil a _ => exact ⟨0,𝟘,Cost.le_refl _,.nil a ha⟩
    | @cons a u b j ca cb _ hstep rest =>
      rcases walk_start rest with hu | heq
      · obtain ⟨l,d,hd,wr⟩ := ih j (by omega) rest hu hb
        exact ⟨l+1,ca ⊕ d,Cost.add_le_add (Cost.le_refl _) hd,.cons ha hstep wr⟩
      · subst u
        cases rest with
        | nil _ _ => exact False.elim (hz hb)
        | @cons u t b j cu cv _ he2 rest2 =>
          have ht : V t := by
            rcases walk_start rest2 with ht | heq
            · exact ht
            · subst t
              exact False.elim (edge_no_loop he2)
          obtain ⟨r,cr,hr,wr⟩ := hg a t ca cu ha ht hstep he2
          obtain ⟨l,cl,hl,wl⟩ := ih j (by omega) rest2 ht hb
          have hh := Cost.add_le_add hr hl
          rw [Cost.add_assoc] at hh
          exact ⟨r+l,cr ⊕ cl,hh,walk_append wr wl⟩

-- Boundary failure for a pair q<p of old neighbors of the missing vertex 0.
def BoundaryBad (S : Int → Prop) (w : Int → C) (n : Int) : Prop :=
  ∃ q p : Int, 0 < q ∧ q < p ∧ p ≤ n ∧ S q ∧ S p ∧
    ¬ (∃ k : Nat, ∃ c : C, c ≼ w q ⊕ w p ∧ Walk S w (Interval 1 n) q p k c)

def TailGood (S : Int → Prop) (w : Int → C) (T : Int) : Prop :=
  ∀ n : Int, T ≤ n → ¬ BoundaryBad S w n

theorem local_good_zero {S : Int → Prop} {w : Int → C} {n : Int}
    (hw : Nonnegative S w) (hg : ¬ BoundaryBad S w n) :
    LocalGood S w (Interval 1 n) 0 := by
  intro a b ca cb ha hb ha0 h0b
  have aa : S a ∧ ca = w a := by
    rcases ha0 with ⟨h,_,_⟩ | ⟨_,hs,he⟩
    · exact False.elim (by have := ha.1; omega)
    · exact ⟨by simpa using hs, by simpa using he⟩
  have bb : S b ∧ cb = w b := by
    rcases h0b with ⟨_,hs,he⟩ | ⟨h,_,_⟩
    · exact ⟨by simpa using hs,by simpa using he⟩
    · exact False.elim (by have := hb.1; omega)
  obtain ⟨hsa,ea⟩ := aa
  obtain ⟨hsb,eb⟩ := bb
  subst ca
  subst cb
  have aux : ∀ q p, Interval 1 n q → Interval 1 n p → q < p →
      S q → S p →
      ∃ k : Nat, ∃ c : C, c ≼ w q ⊕ w p ∧ Walk S w (Interval 1 n) q p k c := by
    intro q p hq hp hqp hsq hsp
    classical
    by_cases h : ∃ k : Nat, ∃ c : C, c ≼ w q ⊕ w p ∧ Walk S w (Interval 1 n) q p k c
    · exact h
    · exact False.elim (hg ⟨q,p,by have := hq.1; omega,hqp,hp.2,hsq,hsp,h⟩)
  by_cases heq : a = b
  · subst b
    have hn := hw a (by have := ha.1; omega) hsa
    have hh := Cost.add_le_add hn hn
    rw [Cost.zero_add] at hh
    exact ⟨0,𝟘,hh,.nil a ha⟩
  · by_cases hab : a < b
    · exact aux a b ha hb hab hsa hsb
    · obtain ⟨k,c,hc,walk⟩ := aux b a hb ha (by omega) hsb hsa
      rw [Cost.add_comm (w b) (w a)] at hc
      exact ⟨k,c,hc,walk_reverse walk⟩

omit [Cost C] in
theorem edge_shift {S : Int → Prop} {w : Int → C} (z a b : Int) (c : C) :
    Edge S w (a+z) (b+z) c ↔ Edge S w a b c := by
  unfold Edge
  have e1 : b+z-(a+z)=b-a := by omega
  have e2 : a+z-(b+z)=a-b := by omega
  rw [e1,e2]
  constructor <;> intro h <;> rcases h with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  · exact Or.inl ⟨by omega,h2,h3⟩
  · exact Or.inr ⟨by omega,h2,h3⟩
  · exact Or.inl ⟨by omega,h2,h3⟩
  · exact Or.inr ⟨by omega,h2,h3⟩

omit [Cost C] in
theorem edge_reflect {S : Int → Prop} {w : Int → C} (z a b : Int) (c : C) :
    Edge S w (z-a) (z-b) c ↔ Edge S w a b c := by
  unfold Edge
  have e1 : z-b-(z-a)=a-b := by omega
  have e2 : z-a-(z-b)=b-a := by omega
  rw [e1,e2]
  constructor <;> intro h <;> rcases h with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  · exact Or.inr ⟨by omega,h2,h3⟩
  · exact Or.inl ⟨by omega,h2,h3⟩
  · exact Or.inr ⟨by omega,h2,h3⟩
  · exact Or.inl ⟨by omega,h2,h3⟩

theorem local_good_left {S : Int → Prop} {w : Int → C} {lo hi : Int}
    (hw : Nonnegative S w) (hg : ¬ BoundaryBad S w (hi-lo+1)) :
    LocalGood S w (Interval lo hi) (lo-1) := by
  intro a b ca cb ha hb hae heb
  let z := lo-1
  have hav : Interval 1 (hi-lo+1) (a-z) := by
    obtain ⟨h1,h2⟩ := ha
    exact ⟨by dsimp [z]; omega,by dsimp [z]; omega⟩
  have hbv : Interval 1 (hi-lo+1) (b-z) := by
    obtain ⟨h1,h2⟩ := hb
    exact ⟨by dsimp [z]; omega,by dsimp [z]; omega⟩
  have h0a : Edge S w (a-z) 0 ca := by
    apply (edge_shift (S:=S) (w:=w) z (a-z) 0 ca).mp
    have e : a-z+z=a := by omega
    rw [e,Int.zero_add]
    exact hae
  have h0b : Edge S w 0 (b-z) cb := by
    apply (edge_shift (S:=S) (w:=w) z 0 (b-z) cb).mp
    have e : b-z+z=b := by omega
    rw [e,Int.zero_add]
    exact heb
  obtain ⟨k,c,hc,walk⟩ := local_good_zero hw hg (a-z) (b-z) ca cb hav hbv h0a h0b
  have hmap : ∀ i, Interval 1 (hi-lo+1) i → Interval lo hi (i+z) := by
    rintro i ⟨h1,h2⟩
    exact ⟨by dsimp [z]; omega,by dsimp [z]; omega⟩
  have ww := walk_map (f:=fun i => i+z) hmap
    (fun i j c he => (edge_shift (S:=S) (w:=w) z i j c).mpr he) walk
  have ea : a-z+z=a := by omega
  have eb : b-z+z=b := by omega
  exact ⟨k,c,hc,by simpa only [ea,eb] using ww⟩

theorem local_good_right {S : Int → Prop} {w : Int → C} {lo hi : Int}
    (hw : Nonnegative S w) (hg : ¬ BoundaryBad S w (hi-lo+1)) :
    LocalGood S w (Interval lo hi) (hi+1) := by
  intro a b ca cb ha hb hae heb
  let z := hi+1
  have hav : Interval 1 (hi-lo+1) (z-a) := by
    obtain ⟨h1,h2⟩ := ha
    exact ⟨by dsimp [z]; omega,by dsimp [z]; omega⟩
  have hbv : Interval 1 (hi-lo+1) (z-b) := by
    obtain ⟨h1,h2⟩ := hb
    exact ⟨by dsimp [z]; omega,by dsimp [z]; omega⟩
  have h0a : Edge S w (z-a) 0 ca := by
    apply (edge_reflect (S:=S) (w:=w) z (z-a) 0 ca).mp
    have e : z-(z-a)=a := by omega
    rw [e,Int.sub_zero]
    exact hae
  have h0b : Edge S w 0 (z-b) cb := by
    apply (edge_reflect (S:=S) (w:=w) z 0 (z-b) cb).mp
    have e : z-(z-b)=b := by omega
    rw [e,Int.sub_zero]
    exact heb
  obtain ⟨k,c,hc,walk⟩ := local_good_zero hw hg (z-a) (z-b) ca cb hav hbv h0a h0b
  have hmap : ∀ i, Interval 1 (hi-lo+1) i → Interval lo hi (z-i) := by
    rintro i ⟨h1,h2⟩
    exact ⟨by dsimp [z]; omega,by dsimp [z]; omega⟩
  have ww := walk_map (f:=fun i => z-i) hmap
    (fun i j c he => (edge_reflect (S:=S) (w:=w) z i j c).mpr he) walk
  have ea : z-(z-a)=a := by omega
  have eb : z-(z-b)=b := by omega
  exact ⟨k,c,hc,by simpa only [ea,eb] using ww⟩

theorem shrink_left {S : Int → Prop} {w : Int → C} {lo hi a b : Int}
    {k : Nat} {c : C} (hw : Nonnegative S w)
    (hg : ¬ BoundaryBad S w (hi-lo+1))
    (walk : Walk S w (Interval (lo-1) hi) a b k c)
    (ha : Interval lo hi a) (hb : Interval lo hi b) :
    ∃ j : Nat, ∃ d : C, d ≼ c ∧ Walk S w (Interval lo hi) a b j d := by
  have hm : ∀ x, Interval (lo-1) hi x → Interval lo hi x ∨ x=lo-1 := by
    rintro x ⟨hl,hu⟩
    by_cases hx : lo ≤ x
    · exact Or.inl ⟨hx,hu⟩
    · exact Or.inr (by omega)
  have ww := walk_mono hm walk
  have hz : ¬ Interval lo hi (lo-1) := by rintro ⟨h,_⟩; omega
  exact erase_vertex hz (local_good_left hw hg) ww ha hb

theorem shrink_right {S : Int → Prop} {w : Int → C} {lo hi a b : Int}
    {k : Nat} {c : C} (hw : Nonnegative S w)
    (hg : ¬ BoundaryBad S w (hi-lo+1))
    (walk : Walk S w (Interval lo (hi+1)) a b k c)
    (ha : Interval lo hi a) (hb : Interval lo hi b) :
    ∃ j : Nat, ∃ d : C, d ≼ c ∧ Walk S w (Interval lo hi) a b j d := by
  have hm : ∀ x, Interval lo (hi+1) x → Interval lo hi x ∨ x=hi+1 := by
    rintro x ⟨hl,hu⟩
    by_cases hx : x ≤ hi
    · exact Or.inl ⟨hl,hx⟩
    · exact Or.inr (by omega)
  have ww := walk_mono hm walk
  have hz : ¬ Interval lo hi (hi+1) := by rintro ⟨_,h⟩; omega
  exact erase_vertex hz (local_good_right hw hg) ww ha hb

theorem trim_left {S : Int → Prop} {w : Int → C} {T n a b : Int}
    (hw : Nonnegative S w) (hg : TailGood S w T) (hn : T ≤ n)
    (ha : Interval 1 n a) (hb : Interval 1 n b)
    (l r k : Nat) (c : C)
    (walk : Walk S w (Interval (1-(l:Int)) (n+(r:Int))) a b k c) :
    ∃ j : Nat, ∃ d : C, d ≼ c ∧ Walk S w (Interval 1 (n+(r:Int))) a b j d := by
  induction l generalizing k c with
  | zero => exact ⟨k,c,Cost.le_refl _,by simpa using walk⟩
  | succ l ih =>
    have e : 1-((l+1:Nat):Int) = (1-(l:Int))-1 := by omega
    rw [e] at walk
    have hlen : T ≤ (n+(r:Int))-(1-(l:Int))+1 := by omega
    have ha' : Interval (1-(l:Int)) (n+(r:Int)) a := by
      obtain ⟨h1,h2⟩ := ha
      exact ⟨by omega,by omega⟩
    have hb' : Interval (1-(l:Int)) (n+(r:Int)) b := by
      obtain ⟨h1,h2⟩ := hb
      exact ⟨by omega,by omega⟩
    obtain ⟨m,cm,hm,wm⟩ := shrink_left hw (hg _ hlen) walk ha' hb'
    obtain ⟨j,d,hj,wj⟩ := ih m cm wm
    exact ⟨j,d,Cost.le_trans hj hm,wj⟩

theorem trim_right {S : Int → Prop} {w : Int → C} {T n a b : Int}
    (hw : Nonnegative S w) (hg : TailGood S w T) (hn : T ≤ n)
    (ha : Interval 1 n a) (hb : Interval 1 n b)
    (r k : Nat) (c : C)
    (walk : Walk S w (Interval 1 (n+(r:Int))) a b k c) :
    ∃ j : Nat, ∃ d : C, d ≼ c ∧ Walk S w (Interval 1 n) a b j d := by
  induction r generalizing k c with
  | zero => exact ⟨k,c,Cost.le_refl _,by simpa using walk⟩
  | succ r ih =>
    have e : n+((r+1:Nat):Int) = (n+(r:Int))+1 := by omega
    rw [e] at walk
    have hlen : T ≤ (n+(r:Int))-1+1 := by omega
    have ha' : Interval 1 (n+(r:Int)) a :=
      ⟨ha.1,by have := ha.2; omega⟩
    have hb' : Interval 1 (n+(r:Int)) b :=
      ⟨hb.1,by have := hb.2; omega⟩
    obtain ⟨m,cm,hm,wm⟩ := shrink_right hw (hg _ hlen) walk ha' hb'
    obtain ⟨j,d,hj,wj⟩ := ih m cm wm
    exact ⟨j,d,Cost.le_trans hj hm,wj⟩

theorem walk_bounded {S : Int → Prop} {w : Int → C} {a b : Int}
    {k : Nat} {c : C} (walk : Walk S w (fun _ => True) a b k c) :
    ∃ lo hi : Int, Walk S w (Interval lo hi) a b k c := by
  induction walk with
  | nil a _ => exact ⟨a,a,.nil a ⟨by omega,by omega⟩⟩
  | @cons a u b j ca cb _ he rest ih =>
    obtain ⟨lo,hi,ww⟩ := ih
    let lo' := min a lo
    let hi' := max a hi
    have ha : Interval lo' hi' a :=
      ⟨Int.min_le_left a lo,Int.le_max_left a hi⟩
    have hm : ∀ x, Interval lo hi x → Interval lo' hi' x := by
      rintro x ⟨h1,h2⟩
      have h3 := Int.min_le_right a lo
      have h4 := Int.le_max_right a hi
      exact ⟨by dsimp [lo']; omega,by dsimp [hi']; omega⟩
    exact ⟨lo',hi',.cons ha he (walk_mono hm ww)⟩

-- Every ambient finite walk between old vertices can be replaced by one
-- staying in the interval, without increasing its total cost.
def Isometric (S : Int → Prop) (w : Int → C) (n : Int) : Prop :=
  ∀ a b : Int, Interval 1 n a → Interval 1 n b →
    ∀ k : Nat, ∀ c : C, Walk S w (fun _ => True) a b k c →
      ∃ j : Nat, ∃ d : C, d ≼ c ∧ Walk S w (Interval 1 n) a b j d

def TailIsometric (S : Int → Prop) (w : Int → C) (T : Int) : Prop :=
  ∀ n : Int, T ≤ n → Isometric S w n

theorem tail_good_implies_isometric {S : Int → Prop} {w : Int → C} {T : Int}
    (hw : Nonnegative S w) (hg : TailGood S w T) : TailIsometric S w T := by
  intro n hn a b ha hb k c walk
  obtain ⟨lo,hi,wb⟩ := walk_bounded walk
  let L := min lo 1
  let R := max hi n
  let l := (1-L).toNat
  let r := (R-n).toNat
  have hL := Int.min_le_right lo 1
  have hR := Int.le_max_right hi n
  have el : (l:Int)=1-L := Int.toNat_of_nonneg (by dsimp [L]; omega)
  have er : (r:Int)=R-n := Int.toNat_of_nonneg (by dsimp [R]; omega)
  have hm : ∀ x, Interval lo hi x → Interval (1-(l:Int)) (n+(r:Int)) x := by
    rintro x ⟨hx1,hx2⟩
    have h1 := Int.min_le_left lo 1
    have h2 := Int.le_max_left hi n
    constructor
    · rw [el]; dsimp [L]; omega
    · rw [er]; dsimp [R]; omega
  have ww := walk_mono hm wb
  obtain ⟨m,cm,hm1,wm⟩ := trim_left hw hg hn ha hb l r k c ww
  obtain ⟨j,d,hj,wj⟩ := trim_right hw hg hn ha hb r m cm wm
  exact ⟨j,d,Cost.le_trans hj hm1,wj⟩

theorem isometric_implies_tail_good {S : Int → Prop} {w : Int → C} {T : Int}
    (hg : TailIsometric S w T) : TailGood S w T := by
  intro n hn ⟨q,p,hq,hqp,hpn,hsq,hsp,hbad⟩
  have hqv : Interval 1 n q := ⟨by omega,by omega⟩
  have hpv : Interval 1 n p := ⟨by omega,hpn⟩
  have he1 : Edge S w q 0 (w q) := Or.inr ⟨hq,by simpa using hsq,by simp⟩
  have he2 : Edge S w 0 p (w p) := Or.inl ⟨by omega,by simpa using hsp,by simp⟩
  have walk : Walk S w (fun _ => True) q p 2 (w q ⊕ w p) := by
    have hh := Walk.cons True.intro he1
      (Walk.cons True.intro he2 (Walk.nil (S:=S) (w:=w) (V:=fun _ => True) p True.intro))
    rw [Cost.add_zero] at hh
    exact hh
  exact hbad (hg n hn q p hqv hpv 2 (w q ⊕ w p) walk)

theorem tail_isometric_iff {S : Int → Prop} {w : Int → C} (hw : Nonnegative S w)
    (T : Int) : TailIsometric S w T ↔ TailGood S w T := by
  exact ⟨isometric_implies_tail_good,tail_good_implies_isometric hw⟩

-- An old interval of length at least 2M contains the alternative two-edge
-- path q -> q+p -> p for every pair of neighbors q,p of the new vertex.
theorem upper_bound {S : Int → Prop} {w : Int → C} (M : Nat)
    (hS : ∀ s : Int, 0 < s → S s → s ≤ (M:Int)) :
    TailGood S w (2*(M:Int)) := by
  intro n hn ⟨q,p,hq,hqp,hpn,hsq,hsp,hbad⟩
  have hqm := hS q hq hsq
  have hpm := hS p (by omega) hsp
  have hqv : Interval 1 n q := ⟨by omega,by omega⟩
  have hpv : Interval 1 n p := ⟨by omega,hpn⟩
  have hmv : Interval 1 n (q+p) := ⟨by omega,by omega⟩
  have he1 : Edge S w q (q+p) (w p) := by
    left
    have e : q+p-q=p := by omega
    exact ⟨by omega,by rw [e]; exact hsp,by rw [e]⟩
  have he2 : Edge S w (q+p) p (w q) := by
    right
    have e : q+p-p=q := by omega
    exact ⟨by omega,by rw [e]; exact hsq,by rw [e]⟩
  have walk : Walk S w (Interval 1 n) q p 2 (w q ⊕ w p) := by
    have hh := Walk.cons hqv he1 (Walk.cons hmv he2 (Walk.nil (S:=S) (w:=w) p hpv))
    rw [Cost.add_zero,Cost.add_comm (w p) (w q)] at hh
    exact hh
  exact hbad ⟨2,w q ⊕ w p,Cost.le_refl _,walk⟩

def Candidate (S : Int → Prop) (w : Int → C) (T : Int) : Prop :=
  T=1 ∨ ∃ n : Int, 1 ≤ n ∧ BoundaryBad S w n ∧ T=n+1

-- Bounded finite scan gives the exact sharp threshold for arbitrary
-- nonnegative weights. No discretization of weights is used.
theorem finite_weighted_exact (S : Int → Prop) (w : Int → C) (M : Nat)
    (hw : Nonnegative S w)
    (hS : ∀ s : Int, 0 < s → S s → s ≤ (M:Int)) :
    ∃ T : Int, 0 < T ∧ Candidate S w T ∧
       (∀ x : Int, Candidate S w x → x ≤ T) ∧
       TailIsometric S w T ∧
       (∀ U : Int, 0 < U → U < T → ¬ TailIsometric S w U) := by
  have hu := upper_bound (w:=w) M hS
  have hb : ∀ x : Int, Candidate S w x → 1 ≤ x ∧ x ≤ (2*M:Nat)+1 := by
    intro x hx
    rcases hx with h | ⟨n,hn,hbad,h⟩
    · omega
    · have hlt : n < 2*(M:Int) := by
        by_cases hh : 2*(M:Int) ≤ n
        · exact False.elim (hu n hh hbad)
        · omega
      constructor <;> omega
  obtain ⟨T,ht,hmax⟩ := bounded_max (Candidate S w) (2*M) (Or.inl rfl) hb
  have hpos : 0 < T := by have := (hb T ht).1; omega
  have htail : TailGood S w T := by
    intro n hn hbad
    have h1 : 1 ≤ n := by omega
    have hle := hmax (n+1) (Or.inr ⟨n,h1,hbad,rfl⟩)
    omega
  have hsharp : ∀ U : Int, 0 < U → U < T → ¬ TailIsometric S w U := by
    intro U hU hUT hgood
    have ht' := isometric_implies_tail_good hgood
    rcases ht with heq | ⟨n,hn,hbad,heq⟩
    · omega
    · exact ht' n (by omega) hbad
  exact ⟨T,hpos,ht,hmax,tail_good_implies_isometric hw htail,hsharp⟩

-- All failures, including isolated failures below T, can independently be
-- tested against a single sufficiently long finite interval.
def ComparedTo (S : Int → Prop) (w : Int → C) (n m : Int) : Prop :=
  ∀ a b : Int, Interval 1 n a → Interval 1 n b →
    ∀ k : Nat, ∀ c : C, Walk S w (Interval 1 m) a b k c →
      ∃ j : Nat, ∃ d : C, d ≼ c ∧ Walk S w (Interval 1 n) a b j d

theorem finite_cutoff_iff (S : Int → Prop) (w : Int → C) (M : Nat)
    (hw : Nonnegative S w) (hS : ∀ s : Int, 0 < s → S s → s ≤ (M:Int))
    (n : Int) (hn : n ≤ 2*(M:Int)) :
    Isometric S w n ↔ ComparedTo S w n (2*(M:Int)) := by
  constructor
  · intro h a b ha hb k c walk
    exact h a b ha hb k c (walk_mono (fun _ _ => True.intro) walk)
  · intro h a b ha hb k c walk
    have ha' : Interval 1 (2*(M:Int)) a :=
      ⟨ha.1,by have := ha.2; omega⟩
    have hb' : Interval 1 (2*(M:Int)) b :=
      ⟨hb.1,by have := hb.2; omega⟩
    have hi := tail_good_implies_isometric hw (upper_bound (w:=w) M hS)
    obtain ⟨j,d,hd,wd⟩ := hi (2*(M:Int)) (by omega) a b ha' hb' k c walk
    obtain ⟨l,e,he,we⟩ := h a b ha hb j d wd
    exact ⟨l,e,Cost.le_trans he hd,we⟩

-- Per-neighbor-pair threshold: although overall isometry can fail again
-- at a later interval length, the availability of a route between a fixed
-- pair of old neighbors is monotone once both are present.
def PairGood (S : Int → Prop) (w : Int → C) (n q p : Int) : Prop :=
  ∃ k : Nat, ∃ c : C, c ≼ w q ⊕ w p ∧ Walk S w (Interval 1 n) q p k c

theorem pair_good_mono {S : Int → Prop} {w : Int → C} {n m q p : Int}
    (hn : n ≤ m) (h : PairGood S w n q p) : PairGood S w m q p := by
  obtain ⟨k,c,hc,walk⟩ := h
  have hv : ∀ x, Interval 1 n x → Interval 1 m x := by
    rintro x ⟨h1,h2⟩
    exact ⟨h1,by omega⟩
  exact ⟨k,c,hc,walk_mono hv walk⟩

theorem pair_good_upper (S : Int → Prop) (w : Int → C) (q p : Int)
    (hq : 0 < q) (hqp : q < p) (hsq : S q) (hsp : S p) :
    PairGood S w (p+q) q p := by
  have hqv : Interval 1 (p+q) q := ⟨by omega,by omega⟩
  have hpv : Interval 1 (p+q) p := ⟨by omega,by omega⟩
  have hmv : Interval 1 (p+q) (p+q) := ⟨by omega,by omega⟩
  have he1 : Edge S w q (p+q) (w p) := by
    left
    have e : p+q-q=p := by omega
    exact ⟨by omega,by rw [e]; exact hsp,by rw [e]⟩
  have he2 : Edge S w (p+q) p (w q) := by
    right
    have e : p+q-p=q := by omega
    exact ⟨by omega,by rw [e]; exact hsq,by rw [e]⟩
  have walk : Walk S w (Interval 1 (p+q)) q p 2 (w q ⊕ w p) := by
    have hh := Walk.cons hqv he1 (Walk.cons hmv he2 (Walk.nil (S:=S) (w:=w) p hpv))
    rw [Cost.add_zero,Cost.add_comm (w p) (w q)] at hh
    exact hh
  exact ⟨2,w q ⊕ w p,Cost.le_refl _,walk⟩

def PairCut (S : Int → Prop) (w : Int → C) (q p m : Int) : Prop :=
  p ≤ m ∧ m ≤ p+q ∧
    ∀ n : Int, p ≤ n → (PairGood S w n q p ↔ m ≤ n)

theorem pair_cut_exists (S : Int → Prop) (w : Int → C) (q p : Int)
    (hq : 0 < q) (hqp : q < p) (hsq : S q) (hsp : S p) :
    ∃ m : Int, PairCut S w q p m := by
  let P : Int → Prop := fun n => p ≤ n ∧ PairGood S w n q p
  have hup : P (p+q) := ⟨by omega,pair_good_upper S w q p hq hqp hsq hsp⟩
  have hcast : ((p+q).toNat:Int) = p+q := Int.toNat_of_nonneg (by omega)
  have hw : ∃ x : Int, 0 < x ∧ x ≤ ((p+q).toNat:Int) ∧ P x :=
    ⟨p+q,by omega,by rw [hcast]; omega,hup⟩
  obtain ⟨m,hm,hP,hmin⟩ := positive_min P (p+q).toNat hw
  have hmp : p ≤ m := hP.1
  have hmpq : m ≤ p+q := hmin (p+q) (by omega) hup
  refine ⟨m,hmp,hmpq,?_⟩
  intro n hn
  constructor
  · intro hg
    exact hmin n (by omega) ⟨hn,hg⟩
  · intro hmn
    exact pair_good_mono hmn hP.2

theorem pair_cut_unique {S : Int → Prop} {w : Int → C} {q p m l : Int}
    (hm : PairCut S w q p m) (hl : PairCut S w q p l) : m = l := by
  have h1 := (hm.2.2 l hl.1).mp ((hl.2.2 l hl.1).mpr (by omega))
  have h2 := (hl.2.2 m hm.1).mp ((hm.2.2 m hm.1).mpr (by omega))
  omega

theorem boundary_windows_iff (S : Int → Prop) (w : Int → C) (n : Int) :
    BoundaryBad S w n ↔
      ∃ q p m : Int, 0 < q ∧ q < p ∧ S q ∧ S p ∧
        PairCut S w q p m ∧ p ≤ n ∧ n < m := by
  constructor
  · rintro ⟨q,p,hq,hqp,hpn,hsq,hsp,hbad⟩
    obtain ⟨m,hm⟩ := pair_cut_exists S w q p hq hqp hsq hsp
    have hnm : n < m := by
      by_cases hh : n < m
      · exact hh
      · exact False.elim (hbad ((hm.2.2 n hpn).mpr (by omega)))
    exact ⟨q,p,m,hq,hqp,hsq,hsp,hm,hpn,hnm⟩
  · rintro ⟨q,p,m,hq,hqp,hsq,hsp,hm,hpn,hnm⟩
    refine ⟨q,p,hq,hqp,hpn,hsq,hsp,?_⟩
    intro hg
    have hh := (hm.2.2 n hpn).mp hg
    omega

-- Exact, monotone-pair formula for the weighted final threshold. A pair
-- whose cut equals p contributes no failed lengths.
theorem weighted_pair_formula (S : Int → Prop) (w : Int → C)
    (hw : Nonnegative S w) (T : Int) :
    TailIsometric S w T ↔ ∀ q p m : Int, 0 < q → q < p → S q → S p →
      PairCut S w q p m → p < m → m ≤ T := by
  rw [tail_isometric_iff hw T]
  constructor
  · intro hg q p m hq hqp hsq hsp hm hpm
    by_cases h : m ≤ T
    · exact h
    · exfalso
      have hb := (boundary_windows_iff S w (m-1)).mpr
        ⟨q,p,m,hq,hqp,hsq,hsp,hm,by omega,by omega⟩
      exact hg (m-1) (by omega) hb
  · intro hg n hn hb
    obtain ⟨q,p,m,hq,hqp,hsq,hsp,hm,hpn,hnm⟩ := (boundary_windows_iff S w n).mp hb
    have h := hg q p m hq hqp hsq hsp hm (by omega)
    omega

-- A concrete integer-cost lower-bound certificate for walks.
def PotentialGood (S : Int → Prop) (w : Int → Int) (V : Int → Prop)
    (f : Int → Int) : Prop :=
  ∀ a b c : Int, V a → V b → Edge S w a b c → f b-f a ≤ c

theorem potential_bound {S V : Int → Prop} {w f : Int → Int}
    {a b : Int} {k : Nat} {c : Int} (hf : PotentialGood S w V f)
    (walk : Walk S w V a b k c) : f b-f a ≤ c := by
  induction walk with
  | nil a _ => change f a-f a ≤ (0:Int); omega
  | @cons a u b j ca cb ha he rest ih =>
    have h := hf a u ca ha (walk_start rest) he
    change f b-f a ≤ ca+cb
    omega

theorem walk_one {S V : Int → Prop} {w : Int → C} {a b : Int} {c : C}
    (ha : V a) (hb : V b) (he : Edge S w a b c) : Walk S w V a b 1 c := by
  have h := Walk.cons ha he (Walk.nil (S:=S) (w:=w) b hb)
  rwa [Cost.add_zero] at h

theorem walk_two {S V : Int → Prop} {w : Int → C} {a b c : Int} {x y : C}
    (ha : V a) (hb : V b) (hc : V c)
    (he1 : Edge S w a b x) (he2 : Edge S w b c y) :
    Walk S w V a c 2 (x ⊕ y) := by
  exact .cons ha he1 (walk_one hb hc he2)

-- Mixed zero and positive example.  S={2,3}, w(2)=0, w(3)=1.
-- The threshold is 4 (equal unit weights would give 5).
def MixedS (s : Int) : Prop := s=2 ∨ s=3
def MixedW (s : Int) : Int := if s=2 then 0 else 1
def MixedPotential (i : Int) : Int := if i=2 then 0 else 2

theorem mixed_nonneg : Nonnegative MixedS MixedW := by
  intro s _ _
  unfold MixedW
  change (0:Int) ≤ (if s=2 then 0 else 1)
  split <;> omega

theorem mixed_potential : PotentialGood MixedS MixedW (Interval 1 3) MixedPotential := by
  intro a b c ha hb he
  have hac : a=1 ∨ a=2 ∨ a=3 := by obtain ⟨h1,h2⟩ := ha; omega
  have hbc : b=1 ∨ b=2 ∨ b=3 := by obtain ⟨h1,h2⟩ := hb; omega
  rcases hac with h | h | h <;> subst a <;>
    rcases hbc with h | h | h <;> subst b <;>
    simp [Edge,MixedS,MixedW,MixedPotential] at he ⊢ <;> omega

theorem mixed_bad_three : BoundaryBad MixedS MixedW 3 := by
  refine ⟨2,3,by omega,by omega,by omega,Or.inl rfl,Or.inr rfl,?_⟩
  rintro ⟨k,c,hc,walk⟩
  have hh := potential_bound mixed_potential walk
  change c ≤ ((MixedW 2)+(MixedW 3)) at hc
  simp [MixedW] at hc
  simp [MixedPotential] at hh
  omega

theorem mixed_tail_four : TailGood MixedS MixedW 4 := by
  intro n hn ⟨q,p,hq,hqp,hpn,hsq,hsp,hbad⟩
  have hqeq : q=2 := by unfold MixedS at hsq hsp; omega
  have hpeq : p=3 := by unfold MixedS at hsq hsp; omega
  subst q
  subst p
  have h2 : Interval 1 n 2 := ⟨by omega,by omega⟩
  have h4 : Interval 1 n 4 := ⟨by omega,by omega⟩
  have h1 : Interval 1 n 1 := ⟨by omega,by omega⟩
  have h3 : Interval 1 n 3 := ⟨by omega,by omega⟩
  have e24 : Edge MixedS MixedW 2 4 0 := by simp [Edge,MixedS,MixedW]
  have e41 : Edge MixedS MixedW 4 1 1 := by simp [Edge,MixedS,MixedW]
  have e13 : Edge MixedS MixedW 1 3 0 := by simp [Edge,MixedS,MixedW]
  have walk : Walk MixedS MixedW (Interval 1 n) 2 3 3 (1:Int) := by
    have h := Walk.cons h2 e24 (walk_two h4 h1 h3 e41 e13)
    exact h
  apply hbad
  exact ⟨3,1,by change (1:Int) ≤ MixedW 2+MixedW 3; simp [MixedW],walk⟩

theorem example_mixed_exact :
    TailIsometric MixedS MixedW 4 ∧
    ∀ U : Int, 0 < U → U < 4 → ¬ TailIsometric MixedS MixedW U := by
  constructor
  · exact tail_good_implies_isometric mixed_nonneg mixed_tail_four
  · intro U _ hu h
    have hh := isometric_implies_tail_good h
    exact hh 3 (by omega) mixed_bad_three

-- Unequal positive example from the original audit: S={1,3,6}, w=(2,1,1).
def UnequalS (s : Int) : Prop := s=1 ∨ s=3 ∨ s=6
def UnequalW (s : Int) : Int := if s=1 then 2 else 1
def UnequalPotential (i : Int) : Int :=
  if i=1 then 0 else if i=2 then 2 else if i=3 then 3
  else if i=4 then 1 else if i=5 then 3 else 4

theorem unequal_nonneg : Nonnegative UnequalS UnequalW := by
  intro s _ _
  change (0:Int) ≤ (if s=1 then 2 else 1)
  split <;> omega

theorem unequal_potential :
    PotentialGood UnequalS UnequalW (Interval 1 6) UnequalPotential := by
  intro a b c ha hb he
  have hac : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by
    obtain ⟨h1,h2⟩ := ha; omega
  have hbc : b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 := by
    obtain ⟨h1,h2⟩ := hb; omega
  rcases hac with h | h | h | h | h | h <;> subst a <;>
    rcases hbc with h | h | h | h | h | h <;> subst b <;>
    simp [Edge,UnequalS,UnequalW,UnequalPotential] at he ⊢ <;> omega

theorem unequal_bad_six : BoundaryBad UnequalS UnequalW 6 := by
  refine ⟨1,6,by omega,by omega,by omega,Or.inl rfl,Or.inr (Or.inr rfl),?_⟩
  rintro ⟨k,c,hc,walk⟩
  have hh := potential_bound unequal_potential walk
  change c ≤ UnequalW 1+UnequalW 6 at hc
  simp [UnequalW] at hc
  simp [UnequalPotential] at hh
  omega

theorem unequal_tail_seven : TailGood UnequalS UnequalW 7 := by
  intro n hn ⟨q,p,hq,hqp,hpn,hsq,hsp,hbad⟩
  have h1 : Interval 1 n 1 := ⟨by omega,by omega⟩
  have h3 : Interval 1 n 3 := ⟨by omega,by omega⟩
  have h4 : Interval 1 n 4 := ⟨by omega,by omega⟩
  have h6 : Interval 1 n 6 := ⟨by omega,by omega⟩
  have h7 : Interval 1 n 7 := ⟨by omega,by omega⟩
  rcases hsq with he | he | he <;> subst q
  · rcases hsp with he | he | he <;> subst p
    · omega
    · have e14 : Edge UnequalS UnequalW 1 4 1 := by simp [Edge,UnequalS,UnequalW]
      have e43 : Edge UnequalS UnequalW 4 3 2 := by simp [Edge,UnequalS,UnequalW]
      have walk : Walk UnequalS UnequalW (Interval 1 n) 1 3 2 (3:Int) :=
        walk_two h1 h4 h3 e14 e43
      exact hbad ⟨2,3,by change (3:Int) ≤ UnequalW 1+UnequalW 3; simp [UnequalW],walk⟩
    · have e17 : Edge UnequalS UnequalW 1 7 1 := by simp [Edge,UnequalS,UnequalW]
      have e76 : Edge UnequalS UnequalW 7 6 2 := by simp [Edge,UnequalS,UnequalW]
      have walk : Walk UnequalS UnequalW (Interval 1 n) 1 6 2 (3:Int) :=
        walk_two h1 h7 h6 e17 e76
      exact hbad ⟨2,3,by change (3:Int) ≤ UnequalW 1+UnequalW 6; simp [UnequalW],walk⟩
  · rcases hsp with he | he | he <;> subst p
    · omega
    · omega
    · have e36 : Edge UnequalS UnequalW 3 6 1 := by simp [Edge,UnequalS,UnequalW]
      have walk : Walk UnequalS UnequalW (Interval 1 n) 3 6 1 (1:Int) :=
        walk_one h3 h6 e36
      exact hbad ⟨1,1,by change (1:Int) ≤ UnequalW 3+UnequalW 6; simp [UnequalW],walk⟩
  · rcases hsp with he | he | he <;> subst p <;> omega

theorem example_unequal_exact :
    TailIsometric UnequalS UnequalW 7 ∧
    ∀ U : Int, 0 < U → U < 7 → ¬ TailIsometric UnequalS UnequalW U := by
  constructor
  · exact tail_good_implies_isometric unequal_nonneg unequal_tail_seven
  · intro U _ hu h
    have hh := isometric_implies_tail_good h
    exact hh 6 (by omega) unequal_bad_six

#print axioms erase_vertex
#print axioms tail_isometric_iff
#print axioms upper_bound
#print axioms finite_weighted_exact
#print axioms finite_cutoff_iff
#print axioms pair_cut_exists
#print axioms boundary_windows_iff
#print axioms weighted_pair_formula
#print axioms example_mixed_exact
#print axioms example_unequal_exact

-- Concrete rational specialization: no common-denominator assumption is
-- present in the statement or its proof.
theorem rational_weighted_exact (S : Int → Prop) (w : Int → Rat) (M : Nat)
    (hw : Nonnegative S w)
    (hS : ∀ s : Int, 0 < s → S s → s ≤ (M:Int)) :
    ∃ T : Int, 0 < T ∧ Candidate S w T ∧
      (∀ x : Int, Candidate S w x → x ≤ T) ∧
      TailIsometric S w T ∧
      (∀ U : Int, 0 < U → U < T → ¬ TailIsometric S w U) :=
  finite_weighted_exact S w M hw hS

#print axioms rational_weighted_exact

end PeriodWeighted
