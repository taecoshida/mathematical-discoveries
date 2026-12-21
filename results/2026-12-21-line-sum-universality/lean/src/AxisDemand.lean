import AxisBinary

namespace AxisRank
deriving instance Fintype for Row

variable {n : ℕ}

abbrev Demand (n : ℕ) :=
  (Label n × Label n) ⊕ (Row n × Label n) ⊕ (Label n × Label n × Label n)

def meets (d : Demand n) (c : Label n → Fin 3) : Prop :=
  match d with
  | .inl (x,y) => x ≠ y → c x ≠ c y
  | .inr (.inl (r,x)) => x ∉ rowSet r → ∀ l ∈ rowSet r, c l ≠ c x
  | .inr (.inr (x,y,z)) =>
      x ≠ y → x ≠ z → y ≠ z → ¬ Prescribed x y z → Rainbow c x y z

theorem row_count (n : ℕ) : Fintype.card (Row n) = (n+2)*(n+1) + 3*n + 8 := by
  rw [← Fintype.card_congr (Row.proxyTypeEquiv n)]
  change Fintype.card (Unit ⊕ Unit ⊕ (_ : Level n) × Bool ⊕ Bool ⊕ Bool ⊕ Fin n ⊕ Edge n) = _
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_bool, edge_count]
  simp [Level]
  ring

theorem demand_count (n : ℕ) :
    Fintype.card (Demand n) = (n+3)^2 * ((n+3)^2+1)^2 := by
  simp only [Demand, Fintype.card_sum, Fintype.card_prod, label_count, row_count]
  ring

theorem demand_bound (n : ℕ) :
    Fintype.card (Demand n) ≤ 2 * (n+3)^6 := by
  rw [demand_count, show 2 * (n+3)^6 = (n+3)^2 * (2 * ((n+3)^2)^2) by ring]
  apply Nat.mul_le_mul_left
  have h : 3 ≤ (n+3)^2 := by
    exact le_trans (by decide : 3 ≤ 3^2) (Nat.pow_le_pow_left (by omega) _)
  nlinarith [Nat.mul_le_mul_left ((n+3)^2) h]

/-- Each demand is individually feasible as soon as unprescribed triples have
allowed witnesses. Trivial or repeated indices place no extra constraints. -/
theorem feasible_meets (ht : ∀ x y z : Label n, x ≠ y → x ≠ z → y ≠ z →
    ¬ Prescribed x y z → ∃ c, Allowed c ∧ Rainbow c x y z) (d : Demand n) :
    ∃ c, Allowed c ∧ meets d c := by
  classical
  open Binary in
    have trivialWitness : ∃ c : Label n → Fin 3, Allowed c :=
      ⟨mark none .extra, mark_allowed _ _⟩
  obtain ⟨c,hc⟩ := trivialWitness
  rcases d with ⟨x,y⟩ | ⟨r,x⟩ | ⟨x,y,z⟩
  · by_cases h : x = y
    · exact ⟨c,hc,fun hh => (hh h).elim⟩
    obtain ⟨w,hw⟩ := Binary.project_separates x y h
    refine ⟨Binary.mark w (Binary.project w y),Binary.mark_allowed _ _,fun _ => ?_⟩
    rw [Binary.mark, ite_eq_right hw, Binary.mark, ite_eq_left rfl]
    decide
  · by_cases h : x ∈ rowSet r
    · exact ⟨c,hc,fun hh => (hh h).elim⟩
    obtain ⟨w,hw⟩ := Binary.project_excludes r x h
    refine ⟨Binary.mark w (Binary.project w x), Binary.mark_allowed _ _,fun _ l hl => ?_⟩
    rw [Binary.mark, ite_eq_right (hw l hl), Binary.mark, ite_eq_left rfl]
    decide
  · by_cases h : x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ¬Prescribed x y z
    · obtain ⟨e,he,hh⟩ := ht x y z h.1 h.2.1 h.2.2.1 h.2.2.2
      exact ⟨e,he,fun _ _ _ _ => hh⟩
    exact ⟨c,hc,fun a b d e => (h ⟨a,b,d,e⟩).elim⟩

variable {B : Type*} [Fintype B]

theorem family_of_meets (color : Label n → B → Fin 3)
    (ha : ∀ b, Allowed (fun l => color l b))
    (hm : ∀ d : Demand n, ∃ b, meets d (fun l => color l b)) :
    Function.Injective color ∧ TernaryAssembly.RealizesRows n color ∧
    ∀ x y z : Label n, x ≠ y → x ≠ z → y ≠ z → ¬ Prescribed x y z →
      ∃ b, Rainbow (fun l => color l b) x y z := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    by_contra hne
    obtain ⟨b,hb⟩ := hm (.inl (x,y))
    exact hb hne (congrFun h b)
  · intro r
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
    · intro z
      symm
      apply rowSet_sum
      ext x
      simp only [Finset.mem_coe, LRBox.active, Finset.mem_filter, Finset.mem_univ,
        true_and, hS]
      constructor
      · intro hx
        by_contra hn
        obtain ⟨b,hb⟩ := hm (.inr (.inl (r,x)))
        obtain ⟨l,hl,he⟩ := hx b
        exact hb hn l hl he
      · exact fun hx _ => ⟨x,hx,rfl⟩
  · intro x y z a b c h
    obtain ⟨i,hi⟩ := hm (.inr (.inr (x,y,z)))
    exact ⟨i,hi a b c h⟩

#print axioms row_count
#print axioms demand_count
#print axioms demand_bound
#print axioms feasible_meets
#print axioms family_of_meets
end AxisRank
