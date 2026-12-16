/- A core-Lean formalization of the equal-positive-weight boundary criterion.
   Every period in S is interpreted as a positive integer step.
   No Mathlib, custom axioms, or sorry. -/
namespace PeriodBoundary

def Edge (S : Int → Prop) (x y : Int) : Prop :=
  (x < y ∧ S (y - x)) ∨ (y < x ∧ S (x - y))

def HasSum (S : Int → Prop) (d : Int) : Prop :=
  ∃ a b : Int, 0 < a ∧ 0 < b ∧ S a ∧ S b ∧ a + b = d

-- There is a path of at most two unit edges from q to q+d
-- inside the old interval [1,n], whenever the endpoints lie there.
def ShortJoin (S : Int → Prop) (n q d : Int) : Prop :=
  Edge S q (q + d) ∨
    ∃ r : Int, 0 < r ∧ r ≤ n ∧ Edge S q r ∧ Edge S r (q + d)

def MinimalPair (S : Int → Prop) (q d : Int) : Prop :=
  0 < d ∧ 0 < q ∧ S q ∧ S (q + d) ∧
    ¬ S d ∧ ¬ HasSum S d ∧
    (∀ t : Int, 0 < t → S t → S (t + d) → q ≤ t)

def PairBlocked (S : Int → Prop) (n q d : Int) : Prop :=
  0 < d ∧ 0 < q ∧ S q ∧ S (q + d) ∧ q + d ≤ n ∧
    ¬ ShortJoin S n q d

-- Exact obstruction window for an individual pair of neighbors of the new point 0.
theorem blocked_iff (S : Int → Prop) (n q d : Int) :
    PairBlocked S n q d ↔ MinimalPair S q d ∧ q + d ≤ n ∧ n < 2*q + d := by
  constructor
  · rintro ⟨hd, hq, hsq, hsp, hn, hbad⟩
    have hnod : ¬ S d := by
      intro hs
      apply hbad
      left
      left
      constructor
      · omega
      · have e : q + d - q = d := by omega
        rw [e]
        exact hs
    have hnosum : ¬ HasSum S d := by
      rintro ⟨a,b,ha,hb,hsa,hsb,hab⟩
      apply hbad
      right
      refine ⟨q+a, by omega, by omega, ?_, ?_⟩
      · left
        constructor
        · omega
        · have e : q + a - q = a := by omega
          rw [e]
          exact hsa
      · left
        constructor
        · omega
        · have e : q + d - (q+a) = b := by omega
          rw [e]
          exact hsb
    have hmin : ∀ t : Int, 0 < t → S t → S (t+d) → q ≤ t := by
      intro t ht hst hstp
      by_cases h : q ≤ t
      · exact h
      · exfalso
        apply hbad
        right
        refine ⟨q-t, by omega, by omega, ?_, ?_⟩
        · right
          constructor
          · omega
          · have e : q - (q-t) = t := by omega
            rw [e]
            exact hst
        · left
          constructor
          · omega
          · have e : q+d-(q-t) = t+d := by omega
            rw [e]
            exact hstp
    have hbound : n < 2*q+d := by
      by_cases h : n < 2*q+d
      · exact h
      · exfalso
        apply hbad
        right
        refine ⟨2*q+d, by omega, by omega, ?_, ?_⟩
        · left
          constructor
          · omega
          · have e : 2*q+d-q = q+d := by omega
            rw [e]
            exact hsp
        · right
          constructor
          · omega
          · have e : 2*q+d-(q+d) = q := by omega
            rw [e]
            exact hsq
    exact ⟨⟨hd,hq,hsq,hsp,hnod,hnosum,hmin⟩,hn,hbound⟩
  · rintro ⟨⟨hd,hq,hsq,hsp,hnod,hnosum,hmin⟩,hn,hbound⟩
    refine ⟨hd,hq,hsq,hsp,hn,?_⟩
    intro h
    rcases h with hdir | ⟨r,hr,hrn,hqr,hrp⟩
    · rcases hdir with ⟨_,hs⟩ | ⟨hrev,_⟩
      · apply hnod
        have e : q+d-q=d := by omega
        rw [e] at hs
        exact hs
      · omega
    · rcases hqr with ⟨hqr,hsqr⟩ | ⟨hrq,hsrq⟩
      · rcases hrp with ⟨hrp,hsrp⟩ | ⟨hpr,hspr⟩
        · apply hnosum
          exact ⟨r-q,q+d-r,by omega,by omega,hsqr,hsrp,by omega⟩
        · have ht : 0 < r-(q+d) := by omega
          have htd : S ((r-(q+d))+d) := by
            have e : (r-(q+d))+d = r-q := by omega
            rw [e]
            exact hsqr
          have hle := hmin (r-(q+d)) ht hspr htd
          omega
      · rcases hrp with ⟨hrp,hsrp⟩ | ⟨hpr,_⟩
        · have ht : 0 < q-r := by omega
          have htd : S ((q-r)+d) := by
            have e : (q-r)+d = q+d-r := by omega
            rw [e]
            exact hsrp
          have hle := hmin (q-r) ht hsrq htd
          omega
        · omega

def BoundaryBad (S : Int → Prop) (n : Int) : Prop :=
  ∃ q d : Int, PairBlocked S n q d

-- The complete set of lengths where the one-point boundary condition fails.
theorem boundary_bad_iff (S : Int → Prop) (n : Int) :
    BoundaryBad S n ↔
      ∃ q d : Int, MinimalPair S q d ∧ q+d ≤ n ∧ n < 2*q+d := by
  constructor
  · rintro ⟨q,d,h⟩
    exact ⟨q,d,(blocked_iff S n q d).mp h⟩
  · rintro ⟨q,d,h⟩
    exact ⟨q,d,(blocked_iff S n q d).mpr h⟩

def TailGood (S : Int → Prop) (T : Int) : Prop :=
  ∀ n : Int, T ≤ n → ¬ BoundaryBad S n

-- Eventual boundary-good threshold: every minimal pair's sum must be ≤ T.
theorem tail_criterion (S : Int → Prop) (T : Int) :
    TailGood S T ↔ ∀ q d : Int, MinimalPair S q d → 2*q+d ≤ T := by
  constructor
  · intro h q d hm
    by_cases hh : 2*q+d ≤ T
    · exact hh
    · exfalso
      have hq : 0 < q := hm.2.1
      have hT : T ≤ 2*q+d-1 := by omega
      apply h (2*q+d-1) hT
      apply (boundary_bad_iff S (2*q+d-1)).mpr
      exact ⟨q,d,hm,by omega,by omega⟩
  · intro h n hn hb
    obtain ⟨q,d,hm,_,hbad⟩ := (boundary_bad_iff S n).mp hb
    have hh := h q d hm
    omega

-- A maximum of {1} and the minimal-pair sums is the sharp positive threshold.
theorem sharp_threshold (S : Int → Prop) (T : Int)
    (_hT : 0 < T)
    (hupper : ∀ q d : Int, MinimalPair S q d → 2*q+d ≤ T)
    (hattain : T = 1 ∨ ∃ q d : Int, MinimalPair S q d ∧ T = 2*q+d) :
    TailGood S T ∧ ∀ U : Int, 0 < U → U < T → ¬ TailGood S U := by
  constructor
  · exact (tail_criterion S T).mpr hupper
  · intro U hU hUT hgood
    rcases hattain with heq | ⟨q,d,hm,heq⟩
    · omega
    · have h := (tail_criterion S U).mp hgood q d hm
      omega

#print axioms blocked_iff
#print axioms boundary_bad_iff
#print axioms tail_criterion
#print axioms sharp_threshold

-- Unweighted graph metric via finite walks, including disconnected cases.
inductive Walk (S : Int → Prop) (V : Int → Prop) : Int → Int → Nat → Prop where
  | nil (a : Int) (ha : V a) : Walk S V a a 0
  | cons {a b c : Int} {k : Nat} (ha : V a) (he : Edge S a b)
      (rest : Walk S V b c k) : Walk S V a c (k+1)

theorem edge_symm {S : Int → Prop} {a b : Int} (h : Edge S a b) :
    Edge S b a := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem edge_no_loop {S : Int → Prop} {a : Int} : ¬ Edge S a a := by
  rintro (⟨h,_⟩ | ⟨h,_⟩) <;> omega

theorem walk_start {S V : Int → Prop} {a b : Int} {k : Nat}
    (w : Walk S V a b k) : V a := by
  cases w with
  | nil _ ha => exact ha
  | cons ha _ _ => exact ha

theorem walk_append {S V : Int → Prop} {a b c : Int} {k l : Nat}
    (u : Walk S V a b k) (v : Walk S V b c l) : Walk S V a c (k+l) := by
  induction u with
  | nil _ _ => simpa using v
  | @cons a b z k ha he rest ih =>
    have h := Walk.cons ha he (ih v)
    have e : k+l+1 = (k+1)+l := by omega
    rw [e] at h
    exact h

theorem walk_mono {S V W : Int → Prop} {a b : Int} {k : Nat}
    (h : ∀ x, V x → W x) (w : Walk S V a b k) : Walk S W a b k := by
  induction w with
  | nil a ha => exact .nil a (h a ha)
  | cons ha he _ ih => exact .cons (h _ ha) he ih

def LocalGood (S V : Int → Prop) (c : Int) : Prop :=
  ∀ a b : Int, V a → V b → Edge S a c → Edge S c b →
    ∃ k : Nat, k ≤ 2 ∧ Walk S V a b k

-- Removing an added vertex with a local length-two reroute cannot shorten any
-- metric distance among the old vertices; every old-to-old walk can be repaired.
theorem erase_vertex {S V : Int → Prop} {c a b : Int} {k : Nat}
    (hc : ¬ V c) (hg : LocalGood S V c)
    (w : Walk S (fun x => V x ∨ x = c) a b k)
    (ha : V a) (hb : V b) :
    ∃ l : Nat, l ≤ k ∧ Walk S V a b l := by
  induction k using Nat.strongRecOn generalizing a b with
  | ind k ih =>
    cases w with
    | nil a _ => exact ⟨0,by omega,.nil a ha⟩
    | @cons a u b j _ hstep rest =>
      rcases walk_start rest with hu | heq
      · obtain ⟨l,hl,wr⟩ := ih j (by omega) rest hu hb
        exact ⟨l+1,by omega,.cons ha hstep wr⟩
      · subst u
        cases rest with
        | nil _ _ => exact False.elim (hc hb)
        | @cons u t b j _ he2 rest2 =>
          have ht : V t := by
            rcases walk_start rest2 with ht | heq
            · exact ht
            · subst t
              exact False.elim (edge_no_loop he2)
          obtain ⟨r,hr,wr⟩ := hg a t ha ht hstep he2
          obtain ⟨l,hl,wl⟩ := ih j (by omega) rest2 ht hb
          exact ⟨r+l,by omega,walk_append wr wl⟩

def Interval (lo hi : Int) (x : Int) : Prop := lo ≤ x ∧ x ≤ hi

-- Translation and reflection preserve the edge relation.
theorem edge_shift {S : Int → Prop} (z a b : Int) :
    Edge S (a+z) (b+z) ↔ Edge S a b := by
  unfold Edge
  have e1 : b+z-(a+z) = b-a := by omega
  have e2 : a+z-(b+z) = a-b := by omega
  rw [e1,e2]
  constructor <;> intro h <;> rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Or.inl ⟨by omega,h2⟩
  · exact Or.inr ⟨by omega,h2⟩
  · exact Or.inl ⟨by omega,h2⟩
  · exact Or.inr ⟨by omega,h2⟩

theorem edge_reflect {S : Int → Prop} (z a b : Int) :
    Edge S (z-a) (z-b) ↔ Edge S a b := by
  unfold Edge
  have e1 : z-b-(z-a) = a-b := by omega
  have e2 : z-a-(z-b) = b-a := by omega
  rw [e1,e2]
  constructor <;> intro h <;> rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Or.inr ⟨by omega,h2⟩
  · exact Or.inl ⟨by omega,h2⟩
  · exact Or.inr ⟨by omega,h2⟩
  · exact Or.inl ⟨by omega,h2⟩

theorem walk_map {S V W : Int → Prop} {f : Int → Int} {a b : Int} {k : Nat}
    (hv : ∀ i, V i → W (f i))
    (he : ∀ i j, Edge S i j → Edge S (f i) (f j))
    (w : Walk S V a b k) : Walk S W (f a) (f b) k := by
  induction w with
  | nil a ha => exact .nil (f a) (hv a ha)
  | cons ha hstep _ ih => exact .cons (hv _ ha) (he _ _ hstep) ih

theorem walk_reverse {S V : Int → Prop} {a b : Int} {k : Nat}
    (w : Walk S V a b k) : Walk S V b a k := by
  induction w with
  | nil a ha => exact .nil a ha
  | @cons a u b k ha he rest ih =>
    have onestep : Walk S V u a 1 :=
      .cons (walk_start rest) (edge_symm he) (.nil a ha)
    exact walk_append ih onestep

-- A boundary condition stated in the arithmetic proof is exactly the local
-- rerouting condition for the omitted point 0.
theorem local_good_zero {S : Int → Prop} {n : Int} (hg : ¬ BoundaryBad S n) :
    LocalGood S (Interval 1 n) 0 := by
  intro a b ha hb ha0 h0b
  have hsa : S a := by
    rcases ha0 with ⟨h,_⟩ | ⟨_,h⟩
    · exact False.elim (by have := ha.1; omega)
    · simpa using h
  have hsb : S b := by
    rcases h0b with ⟨_,h⟩ | ⟨h,_⟩
    · simpa using h
    · exact False.elim (by have := hb.1; omega)
  have aux : ∀ q p : Int, Interval 1 n q → Interval 1 n p →
      q < p → S q → S p →
      ∃ k : Nat, k ≤ 2 ∧ Walk S (Interval 1 n) q p k := by
    intro q p hq hp hqp hsq hsp
    have hjoin : ShortJoin S n q (p-q) := by
      classical
      by_cases h : ShortJoin S n q (p-q)
      · exact h
      · exfalso
        apply hg
        have e : q+(p-q)=p := by omega
        exact ⟨q,p-q,by omega,by have := hq.1; omega,hsq,by rw [e]; exact hsp,
          by rw [e]; exact hp.2,h⟩
    have e : q+(p-q)=p := by omega
    unfold ShortJoin at hjoin
    rw [e] at hjoin
    rcases hjoin with h | ⟨r,hr,hrn,hqr,hrp⟩
    · exact ⟨1,by omega,.cons hq h (.nil p hp)⟩
    · have hrs : Interval 1 n r := ⟨by omega,hrn⟩
      exact ⟨2,by omega,.cons hq hqr (.cons hrs hrp (.nil p hp))⟩
  by_cases heq : a = b
  · subst b
    exact ⟨0,by omega,.nil a ha⟩
  · by_cases hab : a < b
    · exact aux a b ha hb hab hsa hsb
    · obtain ⟨k,hk,w⟩ := aux b a hb ha (by omega) hsb hsa
      exact ⟨k,hk,walk_reverse w⟩

theorem local_good_left {S : Int → Prop} {lo hi : Int}
    (hg : ¬ BoundaryBad S (hi-lo+1)) :
    LocalGood S (Interval lo hi) (lo-1) := by
  intro a b ha hb hae heb
  let z := lo-1
  have hav : Interval 1 (hi-lo+1) (a-z) := by
    obtain ⟨h1,h2⟩ := ha
    exact ⟨by dsimp [z]; omega,by dsimp [z]; omega⟩
  have hbv : Interval 1 (hi-lo+1) (b-z) := by
    obtain ⟨h1,h2⟩ := hb
    exact ⟨by dsimp [z]; omega,by dsimp [z]; omega⟩
  have h0a : Edge S (a-z) 0 := by
    apply (edge_shift (S:=S) z (a-z) 0).mp
    have e : a-z+z = a := by omega
    rw [e,Int.zero_add]
    exact hae
  have h0b : Edge S 0 (b-z) := by
    apply (edge_shift (S:=S) z 0 (b-z)).mp
    have e : b-z+z = b := by omega
    rw [e,Int.zero_add]
    exact heb
  obtain ⟨k,hk,w⟩ := local_good_zero hg (a-z) (b-z) hav hbv h0a h0b
  have hmap : ∀ i, Interval 1 (hi-lo+1) i → Interval lo hi (i+z) := by
    rintro i ⟨h1,h2⟩
    exact ⟨by dsimp [z]; omega,by dsimp [z]; omega⟩
  have w' := walk_map (f:=fun i => i+z) hmap
      (fun i j eh => (edge_shift (S:=S) z i j).mpr eh) w
  have ea : a-z+z = a := by omega
  have eb : b-z+z = b := by omega
  exact ⟨k,hk,by simpa only [ea,eb] using w'⟩

theorem local_good_right {S : Int → Prop} {lo hi : Int}
    (hg : ¬ BoundaryBad S (hi-lo+1)) :
    LocalGood S (Interval lo hi) (hi+1) := by
  intro a b ha hb hae heb
  let z := hi+1
  have hav : Interval 1 (hi-lo+1) (z-a) := by
    obtain ⟨h1,h2⟩ := ha
    exact ⟨by dsimp [z]; omega,by dsimp [z]; omega⟩
  have hbv : Interval 1 (hi-lo+1) (z-b) := by
    obtain ⟨h1,h2⟩ := hb
    exact ⟨by dsimp [z]; omega,by dsimp [z]; omega⟩
  have h0a : Edge S (z-a) 0 := by
    apply (edge_reflect (S:=S) z (z-a) 0).mp
    have e : z-(z-a) = a := by omega
    rw [e,Int.sub_zero]
    exact hae
  have h0b : Edge S 0 (z-b) := by
    apply (edge_reflect (S:=S) z 0 (z-b)).mp
    have e : z-(z-b) = b := by omega
    rw [e,Int.sub_zero]
    exact heb
  obtain ⟨k,hk,w⟩ := local_good_zero hg (z-a) (z-b) hav hbv h0a h0b
  have hmap : ∀ i, Interval 1 (hi-lo+1) i → Interval lo hi (z-i) := by
    rintro i ⟨h1,h2⟩
    exact ⟨by dsimp [z]; omega,by dsimp [z]; omega⟩
  have w' := walk_map (f:=fun i => z-i) hmap
      (fun i j eh => (edge_reflect (S:=S) z i j).mpr eh) w
  have ea : z-(z-a) = a := by omega
  have eb : z-(z-b) = b := by omega
  exact ⟨k,hk,by simpa only [ea,eb] using w'⟩

theorem shrink_left {S : Int → Prop} {lo hi a b : Int} {k : Nat}
    (hg : ¬ BoundaryBad S (hi-lo+1))
    (w : Walk S (Interval (lo-1) hi) a b k)
    (ha : Interval lo hi a) (hb : Interval lo hi b) :
    ∃ j : Nat, j ≤ k ∧ Walk S (Interval lo hi) a b j := by
  have hm : ∀ x, Interval (lo-1) hi x → Interval lo hi x ∨ x = lo-1 := by
    rintro x ⟨hl,hu⟩
    by_cases hx : lo ≤ x
    · exact Or.inl ⟨hx,hu⟩
    · exact Or.inr (by omega)
  have hw := walk_mono hm w
  have hc : ¬ Interval lo hi (lo-1) := by rintro ⟨h,_⟩; omega
  exact erase_vertex hc (local_good_left hg) hw ha hb

theorem shrink_right {S : Int → Prop} {lo hi a b : Int} {k : Nat}
    (hg : ¬ BoundaryBad S (hi-lo+1))
    (w : Walk S (Interval lo (hi+1)) a b k)
    (ha : Interval lo hi a) (hb : Interval lo hi b) :
    ∃ j : Nat, j ≤ k ∧ Walk S (Interval lo hi) a b j := by
  have hm : ∀ x, Interval lo (hi+1) x → Interval lo hi x ∨ x = hi+1 := by
    rintro x ⟨hl,hu⟩
    by_cases hx : x ≤ hi
    · exact Or.inl ⟨hl,hx⟩
    · exact Or.inr (by omega)
  have hw := walk_mono hm w
  have hc : ¬ Interval lo hi (hi+1) := by rintro ⟨_,h⟩; omega
  exact erase_vertex hc (local_good_right hg) hw ha hb

theorem trim_left {S : Int → Prop} {T n : Int} {a b : Int}
    (hg : TailGood S T) (hn : T ≤ n)
    (ha : Interval 1 n a) (hb : Interval 1 n b)
    (l r k : Nat) (w : Walk S (Interval (1-(l:Int)) (n+(r:Int))) a b k) :
    ∃ j : Nat, j ≤ k ∧ Walk S (Interval 1 (n+(r:Int))) a b j := by
  induction l generalizing k with
  | zero => exact ⟨k,by omega,by simpa using w⟩
  | succ l ih =>
    have e : 1-((l+1:Nat):Int) = (1-(l:Int))-1 := by omega
    rw [e] at w
    have hlen : T ≤ (n+(r:Int))-(1-(l:Int))+1 := by omega
    have ha' : Interval (1-(l:Int)) (n+(r:Int)) a := by
      obtain ⟨h1,h2⟩ := ha
      exact ⟨by omega,by omega⟩
    have hb' : Interval (1-(l:Int)) (n+(r:Int)) b := by
      obtain ⟨h1,h2⟩ := hb
      exact ⟨by omega,by omega⟩
    obtain ⟨m,hm,wm⟩ := shrink_left (hg _ hlen) w ha' hb'
    obtain ⟨j,hj,wj⟩ := ih m wm
    exact ⟨j,by omega,wj⟩

theorem trim_right {S : Int → Prop} {T n : Int} {a b : Int}
    (hg : TailGood S T) (hn : T ≤ n)
    (ha : Interval 1 n a) (hb : Interval 1 n b)
    (r k : Nat) (w : Walk S (Interval 1 (n+(r:Int))) a b k) :
    ∃ j : Nat, j ≤ k ∧ Walk S (Interval 1 n) a b j := by
  induction r generalizing k with
  | zero => exact ⟨k,by omega,by simpa using w⟩
  | succ r ih =>
    have e : n+((r+1:Nat):Int) = (n+(r:Int))+1 := by omega
    rw [e] at w
    have hlen : T ≤ (n+(r:Int))-1+1 := by omega
    have ha' : Interval 1 (n+(r:Int)) a := by
      exact ⟨ha.1,by have := ha.2; omega⟩
    have hb' : Interval 1 (n+(r:Int)) b := by
      exact ⟨hb.1,by have := hb.2; omega⟩
    obtain ⟨m,hm,wm⟩ := shrink_right (hg _ hlen) w ha' hb'
    obtain ⟨j,hj,wj⟩ := ih m wm
    exact ⟨j,by omega,wj⟩

theorem walk_bounded {S : Int → Prop} {a b : Int} {k : Nat}
    (w : Walk S (fun _ => True) a b k) :
    ∃ lo hi : Int, Walk S (Interval lo hi) a b k := by
  induction w with
  | nil a _ => exact ⟨a,a,.nil a ⟨by omega,by omega⟩⟩
  | @cons a u b j _ he rest ih =>
    obtain ⟨lo,hi,w⟩ := ih
    let lo' := min a lo
    let hi' := max a hi
    have ha : Interval lo' hi' a :=
      ⟨Int.min_le_left a lo,Int.le_max_left a hi⟩
    have hm : ∀ x, Interval lo hi x → Interval lo' hi' x := by
      rintro x ⟨h1,h2⟩
      have h3 := Int.min_le_right a lo
      have h4 := Int.le_max_right a hi
      exact ⟨by dsimp [lo']; omega,by dsimp [hi']; omega⟩
    exact ⟨lo',hi',.cons ha he (walk_mono hm w)⟩

-- Equality of graph distances, phrased without an infinity convention:
-- every ambient finite walk admits a no-longer walk inside the interval.
def Isometric (S : Int → Prop) (n : Int) : Prop :=
  ∀ a b : Int, Interval 1 n a → Interval 1 n b →
    ∀ k : Nat, Walk S (fun _ => True) a b k →
      ∃ j : Nat, j ≤ k ∧ Walk S (Interval 1 n) a b j

def TailIsometric (S : Int → Prop) (T : Int) : Prop :=
  ∀ n : Int, T ≤ n → Isometric S n

theorem tail_good_implies_isometric {S : Int → Prop} {T : Int}
    (hg : TailGood S T) : TailIsometric S T := by
  intro n hn a b ha hb k w
  obtain ⟨lo,hi,wb⟩ := walk_bounded w
  let L := min lo 1
  let R := max hi n
  let l := (1-L).toNat
  let r := (R-n).toNat
  have hL := Int.min_le_right lo 1
  have hR := Int.le_max_right hi n
  have el : (l:Int) = 1-L := Int.toNat_of_nonneg (by dsimp [L]; omega)
  have er : (r:Int) = R-n := Int.toNat_of_nonneg (by dsimp [R]; omega)
  have hm : ∀ x, Interval lo hi x → Interval (1-(l:Int)) (n+(r:Int)) x := by
    rintro x ⟨hx1,hx2⟩
    have h1 := Int.min_le_left lo 1
    have h2 := Int.le_max_left hi n
    constructor
    · rw [el]
      dsimp [L]
      omega
    · rw [er]
      dsimp [R]
      omega
  have ww := walk_mono hm wb
  obtain ⟨m,hm1,wm⟩ := trim_left hg hn ha hb l r k ww
  obtain ⟨j,hj,wj⟩ := trim_right hg hn ha hb r m wm
  exact ⟨j,by omega,wj⟩

theorem short_walk {S V : Int → Prop} {a b : Int} {k : Nat}
    (w : Walk S V a b k) (hne : a ≠ b) (hk : k ≤ 2) :
    Edge S a b ∨ ∃ r : Int, V r ∧ Edge S a r ∧ Edge S r b := by
  cases w with
  | nil _ _ => exact False.elim (hne rfl)
  | @cons a r b j ha he rest =>
    cases rest with
    | nil _ _ => exact Or.inl he
    | @cons r u b j hr he2 rest2 =>
      have hz : j = 0 := by omega
      subst j
      cases rest2 with
      | nil _ _ => exact Or.inr ⟨r,hr,he,he2⟩

theorem isometric_implies_tail_good {S : Int → Prop} {T : Int}
    (hg : TailIsometric S T) : TailGood S T := by
  intro n hn ⟨q,d,hd,hq,hsq,hsp,hqp,hbad⟩
  have hqv : Interval 1 n q := ⟨by omega,by omega⟩
  have hpv : Interval 1 n (q+d) := ⟨by omega,hqp⟩
  have he1 : Edge S q 0 := Or.inr ⟨by omega,by simpa using hsq⟩
  have he2 : Edge S 0 (q+d) := Or.inl ⟨by omega,by simpa using hsp⟩
  have w : Walk S (fun _ => True) q (q+d) 2 :=
    .cons True.intro he1 (.cons True.intro he2 (.nil _ True.intro))
  obtain ⟨k,hk,wk⟩ := hg n hn q (q+d) hqv hpv 2 w
  rcases short_walk wk (by omega) hk with he | ⟨r,hr,h1,h2⟩
  · exact hbad (Or.inl he)
  · exact hbad (Or.inr ⟨r,by have := hr.1; omega,hr.2,h1,h2⟩)

-- Full graph-theoretic equivalence, not merely an arithmetic local predicate.
theorem tail_isometric_iff (S : Int → Prop) (T : Int) :
    TailIsometric S T ↔ ∀ q d : Int, MinimalPair S q d → 2*q+d ≤ T := by
  constructor
  · intro h
    exact (tail_criterion S T).mp (isometric_implies_tail_good h)
  · intro h
    exact tail_good_implies_isometric ((tail_criterion S T).mpr h)

-- Exact minimum interval length for the original unit-weight graph metric.
theorem sharp_isometric_threshold (S : Int → Prop) (T : Int)
    (hT : 0 < T)
    (hupper : ∀ q d : Int, MinimalPair S q d → 2*q+d ≤ T)
    (hattain : T = 1 ∨ ∃ q d : Int, MinimalPair S q d ∧ T = 2*q+d) :
    TailIsometric S T ∧ ∀ U : Int, 0 < U → U < T → ¬ TailIsometric S U := by
  obtain ⟨htail,hmin⟩ := sharp_threshold S T hT hupper hattain
  exact ⟨tail_good_implies_isometric htail,
    fun U hu hlu h => hmin U hu hlu (isometric_implies_tail_good h)⟩

-- Existence of a maximum of the bounded set of integer candidates.
theorem bounded_max (P : Int → Prop) (m : Nat) (h1 : P 1)
    (hb : ∀ x : Int, P x → 1 ≤ x ∧ x ≤ (m:Int)+1) :
    ∃ T : Int, P T ∧ ∀ x : Int, P x → x ≤ T := by
  classical
  induction m with
  | zero =>
    refine ⟨1,h1,?_⟩
    intro x hx
    have h := (hb x hx).2
    omega
  | succ m ih =>
    by_cases h : P ((m:Int)+2)
    · refine ⟨(m:Int)+2,h,?_⟩
      intro x hx
      have hh := (hb x hx).2
      omega
    · have hsmall : ∀ x : Int, P x → 1 ≤ x ∧ x ≤ (m:Int)+1 := by
        intro x hx
        have hh := hb x hx
        constructor
        · exact hh.1
        · by_cases he : x = (m:Int)+2
          · exact False.elim (h (he ▸ hx))
          · have := hh.2
            omega
      exact ih hsmall

def Candidate (S : Int → Prop) (T : Int) : Prop :=
  T = 1 ∨ ∃ q d : Int, MinimalPair S q d ∧ T = 2*q+d

-- Well-ordering of the positive integers, in a finite-witness form.
theorem positive_min (P : Int → Prop) (m : Nat)
    (hw : ∃ x : Int, 0 < x ∧ x ≤ (m:Int) ∧ P x) :
    ∃ t : Int, 0 < t ∧ P t ∧ ∀ x : Int, 0 < x → P x → t ≤ x := by
  classical
  induction m with
  | zero =>
    obtain ⟨x,hx,hm,_⟩ := hw
    omega
  | succ m ih =>
    by_cases h : ∃ x : Int, 0 < x ∧ x ≤ (m:Int) ∧ P x
    · exact ih h
    · obtain ⟨x,hx,hm,hPx⟩ := hw
      refine ⟨x,hx,hPx,?_⟩
      intro y hy hPy
      by_cases hxy : x ≤ y
      · exact hxy
      · exfalso
        exact h ⟨y,hy,by omega,hPy⟩

-- Every positive difference that is not a singleton or a positive sum
-- has exactly one least realization q, if it has any realization at all.
theorem minimal_pair_exists_iff (S : Int → Prop) (d : Int) :
    (∃ q : Int, MinimalPair S q d) ↔
      0 < d ∧ ¬ S d ∧ ¬ HasSum S d ∧
        ∃ q : Int, 0 < q ∧ S q ∧ S (q+d) := by
  constructor
  · rintro ⟨q,hd,hq,hsq,hsp,hnod,hnosum,_⟩
    exact ⟨hd,hnod,hnosum,q,hq,hsq,hsp⟩
  · rintro ⟨hd,hnod,hnosum,q,hq,hsq,hsp⟩
    have hcast : (q.toNat:Int) = q := Int.toNat_of_nonneg (by omega)
    have hw : ∃ x : Int, 0 < x ∧ x ≤ (q.toNat:Int) ∧ S x ∧ S (x+d) :=
      ⟨q,hq,by omega,hsq,hsp⟩
    obtain ⟨t,ht,⟨hst,hstp⟩,hmin⟩ :=
      positive_min (fun x => S x ∧ S (x+d)) q.toNat hw
    exact ⟨t,hd,ht,hst,hstp,hnod,hnosum,fun x hx hs hs' => hmin x hx ⟨hs,hs'⟩⟩

theorem minimal_pair_unique {S : Int → Prop} {d q r : Int}
    (hq : MinimalPair S q d) (hr : MinimalPair S r d) : q = r := by
  obtain ⟨_,hq,hsq,hsp,_,_,hmin⟩ := hq
  obtain ⟨_,hr,hsr,hsrp,_,_,hmin'⟩ := hr
  have h1 := hmin r hr hsr hsrp
  have h2 := hmin' q hq hsq hsp
  omega

-- Any finite set of positive integer periods has a bounded positive part.
-- This theorem establishes existence/attainment of the maximum as well as
-- the exact minimal graph-isometric interval threshold.
theorem finite_equal_weight_exact (S : Int → Prop) (M : Nat)
    (hS : ∀ s : Int, 0 < s → S s → s ≤ (M:Int)) :
    ∃ T : Int, 0 < T ∧ Candidate S T ∧
      (∀ x : Int, Candidate S x → x ≤ T) ∧
      TailIsometric S T ∧
      (∀ U : Int, 0 < U → U < T → ¬ TailIsometric S U) := by
  have hbound : ∀ x : Int, Candidate S x → 1 ≤ x ∧ x ≤ (2*M:Nat)+1 := by
    intro x hx
    rcases hx with he | ⟨q,d,hm,he⟩
    · omega
    · have hq := hm.2.1
      have hd := hm.1
      have h1 := hS q hq hm.2.2.1
      have h2 := hS (q+d) (by omega) hm.2.2.2.1
      constructor <;> omega
  obtain ⟨T,hattain,hmax⟩ := bounded_max (Candidate S) (2*M) (Or.inl rfl) hbound
  have hT : 0 < T := by have := (hbound T hattain).1; omega
  have hupper : ∀ q d : Int, MinimalPair S q d → 2*q+d ≤ T := by
    intro q d hm
    exact hmax (2*q+d) (Or.inr ⟨q,d,hm,rfl⟩)
  obtain ⟨hiso,hsharp⟩ := sharp_isometric_threshold S T hT hupper hattain
  exact ⟨T,hT,hattain,hmax,hiso,hsharp⟩

def ExampleS (s : Int) : Prop := s = 3 ∨ s = 5 ∨ s = 8

-- Exact example from the original research: periods {3,5,8}, weights 1.
theorem example_3_5_8 :
    TailIsometric ExampleS 8 ∧
      ∀ U : Int, 0 < U → U < 8 → ¬ TailIsometric ExampleS U := by
  apply sharp_isometric_threshold
  · omega
  · intro q d hm
    obtain ⟨hd,hq,hsq,hsp,hnod,_,_⟩ := hm
    unfold ExampleS at hsq hsp hnod
    omega
  · right
    refine ⟨3,2,?_,by omega⟩
    refine ⟨by omega,by omega,Or.inl rfl,Or.inr (Or.inl rfl),?_,?_,?_⟩
    · intro hs
      unfold ExampleS at hs
      omega
    · rintro ⟨a,b,ha,hb,hsa,hsb,hab⟩
      unfold ExampleS at hsa hsb
      omega
    · intro t ht hst _
      unfold ExampleS at hst
      omega

#print axioms erase_vertex
#print axioms tail_isometric_iff
#print axioms sharp_isometric_threshold
#print axioms minimal_pair_exists_iff
#print axioms minimal_pair_unique
#print axioms finite_equal_weight_exact
#print axioms example_3_5_8

end PeriodBoundary
