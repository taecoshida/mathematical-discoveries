import AxisBinary

/-! Polynomial compression. The only combinatorial premise for the final theorem
is the existence of a permitted rainbow witness for every unprescribed triple.
The family itself can be chosen unconditionally to retain every possible witness. -/

namespace AxisRank
open Binary
variable {n : ℕ}

abbrev SmallBlock (n : ℕ) :=
  (Option (Edge n) × Label n) ⊕ (Label n × Label n × Label n)

theorem small_count_exact (n : ℕ) :
    Fintype.card (SmallBlock n) =
    ((n+2)*(n+1)+1)*(n+3)^2 + (n+3)^6 := by
  simp only [SmallBlock, Fintype.card_sum, Fintype.card_prod, Fintype.card_option,
    edge_count, label_count]
  ring

theorem small_count (n : ℕ) : Fintype.card (SmallBlock n) ≤ 2 * (n+3)^6 := by
  have h : (n+2)*(n+1)+1 ≤ (n+3)^4 := by
    apply le_trans _ (Nat.pow_le_pow_right (show 0 < n+3 by omega) (show 2 ≤ 4 by decide))
    nlinarith
  rw [small_count_exact, two_mul]
  exact Nat.add_le_add_right (by
    rw [show (n+3)^6 = (n+3)^4 * (n+3)^2 by ring]
    exact Nat.mul_le_mul_right _ h) _

/-- For each ordered triple, select a witness if one exists. Otherwise assign
a harmless binary coordinate. This does not assume any triple classification. -/
theorem compress (n : ℕ) :
    ∃ color : Label n → SmallBlock n → Fin 3,
      CoversBinary color ∧ (∀ b, Allowed (fun l => color l b)) ∧
      ∀ x y z : Label n, (∃ c, Allowed c ∧ Rainbow c x y z) →
        ∃ b, Rainbow (fun l => color l b) x y z := by
  classical
  have select (x y z : Label n) :
      ∃ c, Allowed c ∧ ((∃ d, Allowed d ∧ Rainbow d x y z) → Rainbow c x y z) := by
    by_cases h : ∃ d, Allowed d ∧ Rainbow d x y z
    · obtain ⟨d,hd,hh⟩ := h
      exact ⟨d,hd,fun _ => hh⟩
    exact ⟨mark none x, mark_allowed _ _, fun hh => (h hh).elim⟩
  choose d hd he using select
  let color : Label n → SmallBlock n → Fin 3 := fun l b =>
    match b with
    | .inl (w,t) => mark w t l
    | .inr (x,y,z) => d x y z l
  refine ⟨color, ?_, ?_, ?_⟩
  · exact fun w t => ⟨.inl (w,t), fun _ => rfl⟩
  · rintro (⟨w,t⟩ | ⟨x,y,z⟩)
    · exact mark_allowed w t
    · exact hd x y z
  · exact fun x y z h => ⟨.inr (x,y,z), he x y z h⟩

theorem small_family (n : ℕ)
    (ht : ∀ x y z : Label n, x ≠ y → x ≠ z → y ≠ z → ¬ Prescribed x y z →
      ∃ c, Allowed c ∧ Rainbow c x y z) :
    ∃ color : Label n → SmallBlock n → Fin 3, Function.Injective color ∧
      TernaryAssembly.RealizesRows n color ∧ (∀ b, Allowed (fun l => color l b)) ∧
      ∀ x y z : Label n, x ≠ y → x ≠ z → y ≠ z → ¬ Prescribed x y z →
        ∃ b, Rainbow (fun l => color l b) x y z := by
  obtain ⟨color,hb,ha,he⟩ := compress n
  exact ⟨color, injective_of_binary hb, rows_of_binary hb ha, ha,
    fun x y z hxy hxz hyz hp => he x y z (ht x y z hxy hxz hyz hp)⟩

#print axioms small_count_exact
#print axioms small_count
#print axioms compress
#print axioms small_family
end AxisRank
