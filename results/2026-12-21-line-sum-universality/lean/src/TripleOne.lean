import TriplePos

namespace AxisRank.Triples
open Label Paint
variable {n : ℕ} {i : Level n} {x : Label n}

def target (a : Vertex n) (v : Vertex n) : C := if v = a then 2 else 0
def liftE (i : Level n) (a : Vertex n) : Paint n :=
  ⟨fun j _ => if j = i then 1 else 0, fun _ => 0, target a⟩

theorem liftE_ok {a : Vertex n} (ha : a ≠ some i) : (liftE i a).Ok := by
  constructor
  · obtain ⟨c,h,g⟩ := missing (target a none) ((liftE i a).e 0 extra)
    exact ⟨c,h,fun _ _ => g⟩
  · exact .inr (.inr rfl)
  · intro j b y _ _
    by_cases hj : j = i
    · subst j; simp [Two,liftE,target,Ne.symm ha]
    · simp [Two,liftE,hj]
  · intros; exact .inr (.inr rfl)

def liftV (a : Vertex n) : Paint n :=
  ⟨fun j _ => target a (some j), fun b => if b then 1 else 0, target a⟩

theorem liftV_ok {a : Vertex n} (ha : a ≠ none) : (liftV a).Ok := by
  constructor
  · obtain ⟨c,h,g⟩ := missing (target a none) (target a (some 0))
    exact ⟨c,h,fun _ _ => g⟩
  · simp [Two,liftV,target,Ne.symm ha]
  · intros; exact .inr (.inl rfl)
  · intros; exact .inr (.inr rfl)

def flat (a b : Vertex n) : Paint n :=
  ⟨fun _ _ => 0, fun _ => 0, fun j => if j = a then 1 else target b j⟩

theorem flat_ok (a b : Vertex n) : (flat a b).Ok := by
  constructor
  · obtain ⟨c,h,g⟩ := missing ((flat a b).v none) 0
    exact ⟨c,h,fun _ _ => g⟩
  · exact .inr (.inr rfl)
  · intros; exact .inr (.inr rfl)
  · intros; exact .inr (.inr rfl)

theorem diff_tails (a b d e : Vertex n) (h : a ≠ d)
    (hx : (∃ i, InE i x) ∨ (∃ u, x = p u)) : Good x (dart a b) (dart d e) := by
  intro _ _ _ _
  refine ⟨_,allowed _ noSwap (flat_ok a d),?_⟩
  have h0 : (flat a d).col noSwap x = 0 := by
    rcases hx with ⟨i,hi⟩|⟨u,rfl⟩
    · rw [col_e _ _ hi]; rfl
    · rfl
  unfold Rainbow; rw [h0]; simp [col_dart,Paint.flip,noSwap,flat,target,Ne.symm h]

def swapOne (a b : Vertex n) : Vertex n → Vertex n → Prop := fun i j => i = a ∧ j = b

def CanLift (x : Label n) (v : Vertex n) : Prop :=
  ∀ a : Vertex n, a ≠ v → ∃ s : Paint n, s.Ok ∧ (∀ w, s.col w x = 1) ∧
    s.f false = 0 ∧ s.v = target a

lemma CanLift.ed {v : Vertex n} (hl : CanLift x v) (a b c : Vertex n)
    (hab : a ≠ b) (hbc : b ≠ c) : Good x (dart a b) (dart a c) := by
  intro _ _ _ _
  have ht : ∃ t, t ≠ v ∧ (t = a ∨ t = b) := by
    by_cases h : a = v
    · subst a; exact ⟨b,hab.symm,.inr rfl⟩
    · exact ⟨a,h,.inl rfl⟩
  obtain ⟨t,ht,he⟩ := ht
  obtain ⟨s,h,hx,hu,hv⟩ := hl t ht
  refine ⟨_,allowed _ (swapOne a b) h,?_⟩
  have h1 : s.flip (swapOne a b) a b := by
    rcases he with rfl|rfl <;> simp [Paint.flip,swapOne,hu,hv,target,hab,hab.symm]
  have h2 : ¬s.flip (swapOne a b) a c := by
    simp [Paint.flip,swapOne,hbc.symm,hab]
  unfold Rainbow
  rw [hx,col_dart,col_dart,ite_eq_left h1,ite_eq_right h2,hv]
  rcases he with rfl|rfl <;> simp [target,hab,hab.symm]

lemma CanLift.same {v : Vertex n} (hl : CanLift x v) (a b c : Vertex n) :
    Good x (dart a b) (dart a c) := by
  by_cases h : b = c
  · subst b; exact fun _ _ hn => False.elim (hn rfl)
  by_cases h' : a = b
  · subst b; exact (hl.ed a c a h (Ne.symm h)).right
  · exact hl.ed a b c h' h

theorem edd (hx : InE i x) (a b d e : Vertex n) :
    Good x (dart a b) (dart d e) := by
  by_cases h : a = d
  · subst d
    have hl : CanLift x (some i) := by
      intro v hv
      refine ⟨_,liftE_ok hv,?_,rfl,rfl⟩
      intro w; rw [col_e _ _ hx]; simp [liftE]
    exact hl.same a b e
  · exact diff_tails a b d e h (.inl ⟨i,hx⟩)

lemma spoke_mem (a b : Vertex n) (hab : a ≠ b) :
    Prescribed (p false) (dart a a) (dart a b) := by
  exact .inl ⟨.spoke ⟨(a,b),hab⟩,by simp [rowSet,dart,hab]⟩

lemma udd (a b c : Vertex n) : Good (p false) (dart a b) (dart a c) := by
  intro _ _ h hn
  have hbc : b ≠ c := fun h' => h (congrArg (dart a) h')
  have hab : a ≠ b := by
    intro h'; subst b; exact hn (spoke_mem a c hbc)
  have hac : a ≠ c := by
    intro h'; subst c
    apply hn
    exact .inl ⟨.spoke ⟨(a,b),hab⟩,by simp [rowSet,dart,hab]⟩
  refine ⟨_,allowed _ (swapAt a) (flat_ok b c),?_⟩
  simp [Rainbow,col_dart,Paint.flip,swapAt,flat,target,hab,hac,hbc.symm]

theorem pdd (u : Bool) (a b d e : Vertex n) :
    Good (p u) (dart a b) (dart d e) := by
  by_cases h : a = d
  · subst d
    cases u with
    | false => exact udd a b e
    | true =>
      have hl : CanLift (p true : Label n) none := by
        intro v hv
        exact ⟨_,liftV_ok hv,fun _ => rfl,rfl,rfl⟩
      exact hl.same a b e
  · exact diff_tails a b d e h (.inr ⟨u,rfl⟩)
end AxisRank.Triples
