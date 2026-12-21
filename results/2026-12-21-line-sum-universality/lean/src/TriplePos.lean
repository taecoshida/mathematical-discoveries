import TripleCore
namespace AxisRank.Triples
open Label Paint
variable {n : ℕ} {i j k : Level n} {x y z : Label n}

def prev (i : Level n) : Vertex n := Fin.cases none (fun j => some j.castSucc) i
@[simp] theorem prev_zero : prev (0 : Level n) = none := by simp [prev]
@[simp] theorem prev_succ (i : Fin n) : prev i.succ = some i.castSucc := by simp [prev]
theorem prev_ne (i : Level n) : some i ≠ prev i := by
  cases i using Fin.cases with
  | zero => simp
  | succ j =>
    simp only [prev_succ,ne_eq,Option.some.injEq]
    intro h; have := congrArg Fin.val h; simp at this

noncomputable def splitE (i : Level n) (y : Label n) : Paint n := by
  classical
  exact ⟨fun j z => if j = i then (if z = y then 2 else 1) else 0,
         fun _ => 0, fun v => if v = prev i then 1 else 0⟩

theorem splitE_ok (i : Level n) (y : Label n) : (splitE i y).Ok := by
  classical
  constructor
  · by_cases h : i = 0
    · subst i
      refine ⟨0, by simp [splitE], ?_⟩
      intro x _
      simp [splitE]; split <;> decide
    · exact ⟨2, by simp [splitE]; split <;> decide, by simp [splitE,Ne.symm h]⟩
  · exact .inr (.inr rfl)
  · intro k b z _ _
    by_cases h : k = i
    · subst k; simp [splitE,Two,prev_ne]
    · simp [splitE,Two,h]
  · intro j
    by_cases h : j.succ = i
    · subst i; simp [splitE,Two]; split_ifs <;> simp_all
    · simp [splitE,Two,h]

def splitP (n : ℕ) : Paint n := ⟨fun _ _ => 0, fun b => if b then 2 else 1,
  fun v => if v = none then 1 else 0⟩
theorem splitP_ok (n : ℕ) : (splitP n).Ok := by
  constructor
  · exact ⟨2, by simp [splitP], by simp [splitP]⟩
  · exact .inl rfl
  · intros; exact .inr (.inl rfl)
  · intros; exact .inr (.inr rfl)

noncomputable def cross (i : Level n) (x : Label n) : Paint n := by
  classical
  exact ⟨fun j z => if j = i ∧ z = x then 2 else 0,
    fun _ => 1, fun v => if v = some i then 1 else 0⟩

theorem cross_ok (i : Level n) (x : Label n) : (cross i x).Ok := by
  classical
  constructor
  · refine ⟨1, by simp [cross], ?_⟩
    intro z _; simp [cross]; split <;> decide
  · exact .inr (.inr rfl)
  · intro j b y _ _
    by_cases h : j = i <;> simp [cross,Two,h]
  · intro j
    by_cases h : j.succ = i
    · subst i
      have h' : j.castSucc ≠ j.succ := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [cross,Two,h']; split_ifs <;> simp_all
    · simp [cross,Two,h]

def distinctE (i j : Level n) : Paint n :=
  ⟨fun k _ => if k = i then 1 else if k = j then 2 else 0, fun _ => 0, fun _ => 0⟩

theorem distinctE_ok (i j : Level n) : (distinctE i j).Ok := by
  constructor
  · obtain ⟨a,h,g⟩ := missing 0 ((distinctE i j).e 0 extra)
    exact ⟨a,h,fun _ _ => g⟩
  · exact .inl rfl
  · intros; exact .inl rfl
  · intros; exact .inr (.inr rfl)

def highV (i : Level n) : Paint n :=
  ⟨fun k _ => if k = i then 2 else 0, fun b => if b then 1 else 0, fun _ => 0⟩

theorem highV_ok (hi : i ≠ 0) : (highV i).Ok := by
  constructor
  · exact ⟨1, by simp [highV], by simp [highV,Ne.symm hi]⟩
  · exact .inl rfl
  · intro j b x _ h
    rcases h with rfl|rfl <;> simp [highV,Two,Ne.symm hi]
  · intros; exact .inr (.inr rfl)

def noSwap : Vertex n → Vertex n → Prop := fun _ _ => False
def swapAt (v : Vertex n) : Vertex n → Vertex n → Prop := fun a _ => a = v

theorem separate_dart (s : Paint n) (h : s.Ok) (a b : Vertex n)
    (hx : ∀ w, s.col w x = 1) (hy : ∀ w, s.col w y = 2)
    (hu : s.f false = 0 ∨ s.f false = 1)
    (v : Vertex n) (hv : ∀ k, s.v k = if k = v then 1 else 0)
    (hp : Prescribed x y (vertex v)) : Good x y (dart a b) := by
  intro _ _ _ hn
  by_cases ha : a = v
  · subst a
    have hb : b ≠ v := by intro h'; subst b; simp at hn; exact hn hp
    refine ⟨_,s.allowed (swapAt v) h,?_⟩
    rcases hu with hu|hu <;>
      simp [Rainbow,hx,hy,col_dart,Paint.flip,swapAt,hv,hb,hu]
  · exact ⟨_,s.allowed noSwap h,by simp [Rainbow,hx,hy,col_dart,Paint.flip,noSwap,hv,ha]⟩

lemma inBase (hx : InE 0 x) : x ∈ rowSet .baseE := by
  rcases hx with rfl|rfl|⟨_,rfl⟩ <;> simp [rowSet]

lemma inLink (j : Fin n) (hx : InE j.succ x) : x ∈ rowSet (.link j) := by
  rcases hx with rfl|rfl|⟨h,_⟩
  · simp [rowSet]
  · simp [rowSet]
  · exact False.elim (Fin.succ_ne_zero _ h)

lemma sameE_row (hx : InE i x) (hy : InE i y) : Prescribed x y (vertex (prev i)) := by
  left
  cases i using Fin.cases with
  | zero => exact ⟨.baseE,inBase hx,inBase hy,by simp [rowSet]⟩
  | succ j => exact ⟨.link j,inLink j hx,inLink j hy,by simp [rowSet]⟩

lemma pe_row (hx : InE i x) {b : Bool} (h : b = false ∨ i = 0) :
    Prescribed (p b) x (vertex (some i)) := by
  left
  rcases hx with rfl|rfl|⟨rfl,rfl⟩
  · rcases h with rfl|rfl
    · exact ⟨.star i false,by simp [rowSet]⟩
    · cases b
      · exact ⟨.star 0 false,by simp [rowSet]⟩
      · exact ⟨.starV false,by simp [rowSet]⟩
  · rcases h with rfl|rfl
    · exact ⟨.star i true,by simp [rowSet]⟩
    · cases b
      · exact ⟨.star 0 true,by simp [rowSet]⟩
      · exact ⟨.starV true,by simp [rowSet]⟩
  · exact ⟨.starExtra b,by simp [rowSet]⟩

theorem eed (hx : InE i x) (hy : InE j y) (a b : Vertex n) : Good x y (dart a b) := by
  classical
  by_cases h : i = j
  · subst j
    intro hxy
    refine separate_dart _ (splitE_ok i y) a b ?_ ?_ (.inl rfl) (prev i) (fun _ => rfl)
      (sameE_row hx hy) hxy
    · intro w; rw [col_e _ _ hx]; simp [splitE,hxy]
    · intro w; rw [col_e _ _ hy]; simp [splitE]
  · intro _ _ _ _
    refine ⟨_,allowed _ noSwap (distinctE_ok i j),?_⟩
    unfold Rainbow
    rw [col_e _ _ hx,col_e _ _ hy]
    simp [col_dart,Paint.flip,noSwap,distinctE,Ne.symm h]

theorem ped (u : Bool) (hx : InE i x) (a b : Vertex n) : Good (p u) x (dart a b) := by
  classical
  by_cases h : u = false ∨ i = 0
  · refine separate_dart _ (cross_ok i x) a b (fun _ => rfl) ?_ (.inr rfl) (some i)
      (fun _ => rfl) (pe_row hx h)
    intro w; rw [col_e _ _ hx]; simp [cross]
  · have hi : i ≠ 0 := fun hi => h (.inr hi)
    have hu : u = true := by cases u <;> simp_all
    subst u
    intro _ _ _ _
    refine ⟨_,allowed _ noSwap (highV_ok hi),?_⟩
    unfold Rainbow
    rw [col_e _ _ hx]
    simp [col_dart,Paint.flip,noSwap,highV]

theorem ppd (u v : Bool) (a b : Vertex n) : Good (p u) (p v) (dart a b) := by
  have h : Good (p false) (p true) (dart a b) := by
    refine separate_dart _ (splitP_ok n) a b (fun _ => rfl) (fun _ => rfl)
      (.inr rfl) none (fun _ => rfl) (.inl ⟨.baseP,by simp [rowSet]⟩)
  cases u <;> cases v
  · exact fun h' => False.elim (h' rfl)
  · exact h
  · exact h.left
  · exact fun h' => False.elim (h' rfl)

theorem ppe (u v : Bool) (hx : InE i x) : Good (p u) (p v) x := by
  intro huv _ _ _
  refine ⟨_,allowed _ noSwap (splitP_ok n),?_⟩
  unfold Rainbow
  rw [col_e _ _ hx]
  cases u <;> cases v <;> simp_all [splitP]

theorem eep (hx : InE i x) (hy : InE j y) (u : Bool) : Good x y (p u) := by
  classical
  intro hxy _ _ _
  by_cases h : i = j
  · subst j
    refine ⟨_,allowed _ noSwap (splitE_ok i y),?_⟩
    unfold Rainbow
    rw [col_e _ _ hx,col_e _ _ hy]
    simp [splitE,hxy]
  · refine ⟨_,allowed _ noSwap (distinctE_ok i j),?_⟩
    unfold Rainbow
    rw [col_e _ _ hx,col_e _ _ hy]
    simp [distinctE,Ne.symm h]

lemma sameE_other (hx : InE i x) (hy : InE i y) (hz : InE k z) (h : k ≠ i) :
    Good x y z := by
  classical
  intro hxy _ _ _
  refine ⟨_,allowed _ noSwap (splitE_ok i y),?_⟩
  unfold Rainbow
  rw [col_e _ _ hx,col_e _ _ hy,col_e _ _ hz]
  simp [splitE,hxy,h]

theorem eee (hx : InE i x) (hy : InE j y) (hz : InE k z) : Good x y z := by
  by_cases h : i = j
  · subst j
    by_cases h' : k = i
    · subst k
      intro a b c hn
      by_cases hi : i = 0
      · subst i
        exact False.elim (hn (.inl ⟨.baseE,inBase hx,inBase hy,inBase hz⟩))
      · simp [InE,hi] at hx hy hz
        rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;> simp_all
    · exact sameE_other hx hy hz h'
  by_cases h' : k = i
  · subst k; exact (sameE_other hx hz hy (Ne.symm h)).right
  by_cases h'' : k = j
  · subst k; exact (sameE_other hy hz hx h).right.left
  intro _ _ _ _
  refine ⟨_,allowed _ noSwap (distinctE_ok i j),?_⟩
  unfold Rainbow
  rw [col_e _ _ hx,col_e _ _ hy,col_e _ _ hz]
  simp [distinctE,Ne.symm h,h',h'']

theorem ppp (u v w : Bool) : Good (p u : Label n) (p v) (p w) := by
  intro a b c
  cases u <;> cases v <;> cases w <;> simp_all

end AxisRank.Triples
