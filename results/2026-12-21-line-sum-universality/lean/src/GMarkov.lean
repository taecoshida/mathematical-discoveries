import Graver

namespace Q4
variable {A B : Type*}

def posTable (h : B → ℤ) : B → ℤ := fun i => max (h i) 0
def negTable (h : B → ℤ) : B → ℤ := fun i => max (-h i) 0

theorem parts_sub (h : B → ℤ) : posTable h - negTable h = h := by
  funext i
  simp only [Pi.sub_apply, posTable, negTable]
  omega

/-- The support restriction, if any, belongs in the difference kernel K. -/
def NonnegFiber (K : (B → ℤ) → Prop) (a b : B → ℤ) : Prop :=
  (∀ i, 0 ≤ b i) ∧ K (b - a)

def TwoPoint (K : (B → ℤ) → Prop) (h : B → ℤ) : Prop :=
  negTable h ≠ posTable h ∧
    ∀ b, NonnegFiber K (negTable h) b ↔ b = negTable h ∨ b = posTable h

def MoveStep (K moves : (B → ℤ) → Prop) (a x y : B → ℤ) : Prop :=
  NonnegFiber K a y ∧ (moves (y - x) ∨ moves (x - y))

/-- Connectivity by moves up to sign. No finiteness or minimality is needed. -/
def Markov (K moves : (B → ℤ) → Prop) : Prop :=
  ∀ a b, (∀ i, 0 ≤ a i) → NonnegFiber K a b →
    Relation.ReflTransGen (MoveStep K moves a) a b

def Indispensable (K : (B → ℤ) → Prop) (h : B → ℤ) : Prop :=
  ∀ moves, Markov K moves → moves h ∨ moves (-h)

theorem TwoPoint.indispensable {K : (B → ℤ) → Prop} {h : B → ℤ}
    (ht : TwoPoint K h) : Indispensable K h := by
  intro moves hm
  have aux (b) (p : Relation.ReflTransGen (MoveStep K moves (negTable h)) (negTable h) b) :
      b = negTable h ∨ moves h ∨ moves (-h) := by
    induction p with
    | refl => exact .inl rfl
    | @tail x y _ step ih =>
      rcases ih with rfl|e
      · rcases (ht.2 y).mp step.1 with e|rfl
        · exact .inl e
        · right
          simpa only [parts_sub, show negTable h - posTable h = -h by
            rw [← neg_sub, parts_sub]] using step.2
      · exact .inr e
  exact (aux _ (hm _ _ (fun _ => le_max_right _ _) ((ht.2 _).mpr (.inr rfl)))).resolve_left
    (Ne.symm ht.1)

/-- Both signs impose the two coordinate bounds in the source orthant. -/
theorem signedCopy_twoPoint (F : (A → ℤ) → B → ℤ)
    (K : (A → ℤ) → Prop) (L : (B → ℤ) → Prop)
    (hs : SignedCopy F) (hp : ∀ i, ∃ x, ∀ y, F y x = y i)
    (hn : ∀ i, ∃ x, ∀ y, F y x = -y i)
    (hl : L 0) (hf : ∀ y, K y → L (F y))
    (hi : ∀ g, L g → ∃ z, K z ∧ g = F z)
    (y : A → ℤ) (hy : Graver K y) : TwoPoint L (F y) := by
  constructor
  · intro e
    have he := parts_sub (F y)
    rw [e, sub_self] at he
    apply hy.2.1
    funext i
    obtain ⟨x,hx⟩ := hp i
    simpa only [Pi.zero_apply,hx] using congrFun he.symm x
  intro b
  constructor
  · rintro ⟨hb,hg⟩
    obtain ⟨z,hz,he⟩ := hi _ hg
    by_cases h : z = 0
    · rw [h,hs.zero] at he
      exact .inl (sub_eq_zero.mp he)
    have hc : Conformal z y := by
      intro i
      obtain ⟨p,hp'⟩ := hp i
      obtain ⟨n,hn'⟩ := hn i
      have ep := congrFun he p
      have en := congrFun he n
      simp only [Pi.sub_apply,negTable,hp',hn'] at ep en
      have bp := hb p
      have bn := hb n
      rcases le_total 0 (y i) with hpos|hneg
      · have hz' : 0 ≤ z i := by omega
        exact ⟨mul_nonneg hz' hpos, by rw [abs_of_nonneg hz',abs_of_nonneg hpos]; omega⟩
      · have hz' : z i ≤ 0 := by omega
        exact ⟨mul_nonneg_of_nonpos_of_nonpos hz' hneg,
          by rw [abs_of_nonpos hz',abs_of_nonpos hneg]; omega⟩
    rw [hy.2.2 z hz h hc] at he
    exact .inr (sub_left_injective (he.trans (parts_sub _).symm))
  · rintro (rfl|rfl)
    · exact ⟨fun _ => le_max_right _ _, by rw [sub_self]; exact hl⟩
    · exact ⟨fun _ => le_max_right _ _, by rw [parts_sub]; exact hf _ hy.1⟩
#print axioms signedCopy_twoPoint
#print axioms TwoPoint.indispensable
end Q4
