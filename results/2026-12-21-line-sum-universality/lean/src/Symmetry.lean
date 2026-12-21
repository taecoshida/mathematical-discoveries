import AxisSampler
import AxisProbability
import Mathlib.Data.Fintype.Perm

/-! The six renamings of the colors preserve the repaired sampler. -/
namespace AxisRank.Sampler
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem allowed_perm (σ : Equiv.Perm (Fin 3)) {c : Tape n}
    (hc : Allowed c) : Allowed (σ ∘ c) := by
  constructor
  · intro r
    obtain ⟨a,ha⟩ := hc.1 r
    exact ⟨σ a, fun l hl => σ.injective.ne (ha l hl)⟩
  · intro e
    simpa only [Function.comp_apply, Equiv.apply_eq_iff_eq] using hc.2 e

theorem meets_perm (σ : Equiv.Perm (Fin 3)) (d : Demand n) (c : Tape n) :
    meets d (σ ∘ c) ↔ meets d c := by
  rcases d with ⟨x,y⟩ | ⟨r,x⟩ | ⟨x,y,z⟩ <;>
    simp [meets, Rainbow, Function.comp_apply]

theorem extends_perm (σ : Equiv.Perm (Fin 3)) (t : Tape n) (s : Finset (Label n)) :
    Extends (σ ∘ t) s ↔ Extends t s := by
  constructor
  · rintro ⟨c,hc,he⟩
    refine ⟨σ.symm ∘ c, allowed_perm _ hc, fun l hl => ?_⟩
    exact (σ.eq_symm_apply).mpr (he l hl)
  · rintro ⟨c,hc,he⟩
    exact ⟨σ ∘ c, allowed_perm _ hc, fun l hl => congrArg σ (he l hl)⟩

theorem sample_perm (σ : Equiv.Perm (Fin 3)) (t : Tape n) :
    sample (σ ∘ t) = σ ∘ sample t := by
  funext x
  by_cases h : Extends t (deps x) <;> simp [sample, extends_perm, h]

private theorem perm_ext_two {σ τ : Equiv.Perm (Fin 3)} {a b : Fin 3}
    (hab : a ≠ b) (ha : σ a = τ a) (hb : σ b = τ b) : σ = τ := by
  apply Equiv.ext
  intro x
  by_cases hxa : x = a
  · exact hxa.symm ▸ ha
  by_cases hxb : x = b
  · exact hxb.symm ▸ hb
  have h₀ := σ.injective.ne hab
  have h₁ := σ.injective.ne hxa
  have h₂ := σ.injective.ne hxb
  have h₃ := τ.injective.ne hxa
  have h₄ := τ.injective.ne hxb
  omega

/-- A demand met by a constant coloring is vacuous. -/
theorem constant_meets_all (d : Demand n) {a : Fin 3} (h : meets d (fun _ => a)) :
    ∀ c : Tape n, meets d c := by
  intro c
  rcases d with ⟨x,y⟩ | ⟨r,x⟩ | ⟨x,y,z⟩
  · exact fun hxy => (h hxy rfl).elim
  · exact fun hx l hl => (h hx l hl rfl).elim
  · exact fun hxy hxz hyz hp => ((h hxy hxz hyz hp).1 rfl).elim

/-- A successful cylinder for a nonvacuous demand uses at least two colors. -/
theorem cylinder_two_colors (d : Demand n) (hd : ¬ ∀ c : Tape n, meets d c)
    (s : Finset (Label n)) (w : Tape n)
    (hw : ∀ t : Tape n, (∀ l ∈ s, t l = w l) → meets d (sample t)) :
    ∃ i ∈ s, ∃ j ∈ s, w i ≠ w j := by
  by_contra! h
  have hconst : ∃ a : Fin 3, ∀ l ∈ s, a = w l := by
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi⟩ := hs
      exact ⟨w i, h i hi⟩
    · exact ⟨0, fun l hl => (hs ⟨l,hl⟩).elim⟩
  obtain ⟨a,ha⟩ := hconst
  have he : sample (n := n) (fun _ => a) = fun _ => a := by
    funext x
    simp [sample]
  have hm := hw (fun _ => a) ha
  rw [he] at hm
  exact hd (constant_meets_all d hm)

/-- If a tape belongs to two renamed cylinders, the permutations agree. -/
theorem cylinder_perm_unique (s : Finset (Label n)) (w : Tape n)
    (h2 : ∃ i ∈ s, ∃ j ∈ s, w i ≠ w j)
    {σ τ : Equiv.Perm (Fin 3)} {t : Tape n}
    (hσ : ∀ l ∈ s, t l = σ (w l)) (hτ : ∀ l ∈ s, t l = τ (w l)) : σ = τ := by
  obtain ⟨i,hi,j,hj,hij⟩ := h2
  exact perm_ext_two hij ((hσ i hi).symm.trans (hτ i hi)) ((hσ j hj).symm.trans (hτ j hj))

/-- Membership in a cylinder with specified values. -/
def AgreesOn (s : Finset (Label n)) (w t : Tape n) : Prop := ∀ l ∈ s, t l = w l

/-- Six disjoint copies of the original cylinder inject into the successful event. -/
theorem six_count (d : Demand n) (s : Finset (Label n)) (w : Tape n)
    (hw : ∀ t : Tape n, (∀ l ∈ s, t l = w l) → meets d (sample t))
    (h2 : ∃ i ∈ s, ∃ j ∈ s, w i ≠ w j) :
    6 * Fintype.card {t : Tape n // AgreesOn s w t} ≤
      Fintype.card {t : Tape n // meets d (sample t)} := by
  let C := {t : Tape n // AgreesOn s w t}
  let f : Equiv.Perm (Fin 3) × C → {t : Tape n // meets d (sample t)} :=
    fun ⟨σ,t⟩ => ⟨σ ∘ t.val, by
      rw [sample_perm, meets_perm]
      exact hw _ t.property⟩
  have hinj : Function.Injective f := by
    rintro ⟨σ,t⟩ ⟨τ,u⟩ h
    have he : σ ∘ t.val = τ ∘ u.val := congrArg Subtype.val h
    have hσ : σ = τ := by
      apply cylinder_perm_unique s w h2 (t := σ ∘ t.val)
      · exact fun l hl => congrArg σ (t.property l hl)
      · rw [he]
        exact fun l hl => congrArg τ (u.property l hl)
    subst τ
    have ht : t = u := Subtype.ext (funext fun i => σ.injective (congrFun he i))
    rw [ht]
  have h := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin] at h
  exact h

private theorem six_prob {N C G : ℕ} (hc : N ≤ 3^11 * C) (hg : 6 * C ≤ G) :
    6 * ((3:ℝ)^11)⁻¹ * N ≤ G := by
  have h : ((3:ℝ)^11)⁻¹ * N ≤ C := by
    apply (inv_mul_le_iff₀ (by positivity : (0:ℝ) < 3^11)).mpr
    exact_mod_cast hc
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 6)).trans ?_
  exact_mod_cast hg

/-- A width-11 witness gives a uniform success fraction at least 6 / 3^11.
For a vacuous demand the full tape space succeeds. -/
theorem success_six (d : Demand n)
    (hc : ∃ (s : Finset (Label n)) (w : Tape n), s.card ≤ 11 ∧
      ∀ t : Tape n, (∀ l ∈ s, t l = w l) → meets d (sample t)) :
    6 * ((3:ℝ)^11)⁻¹ * (Fintype.card (Tape n) : ℝ) ≤
      (Fintype.card {t : Tape n // meets d (sample t)} : ℝ) := by
  by_cases hd : ∀ c : Tape n, meets d c
  · let f : Tape n → {t : Tape n // meets d (sample t)} := fun t => ⟨t, hd _⟩
    have hi : Function.Injective f := fun _ _ h => congrArg Subtype.val h
    apply le_trans (mul_le_of_le_one_left (by positivity) (by norm_num))
    exact_mod_cast Fintype.card_le_of_injective f hi
  obtain ⟨s,w,hs,hw⟩ := hc
  have h2 := cylinder_two_colors d hd s w hw
  refine six_prob ?_ (six_count d s w hw h2)
  have h := LRDiscovery.cylinder_count (AgreesOn s w) s w (fun _ ht => ht)
  rw [Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hs))

/-- The exponent ten is a probability estimate, not a cylinder width. -/
theorem success10 (d : Demand n)
    (hc : ∃ (s : Finset (Label n)) (w : Tape n), s.card ≤ 11 ∧
      ∀ t : Tape n, (∀ l ∈ s, t l = w l) → meets d (sample t)) :
    ((3:ℝ)^10)⁻¹ * (Fintype.card (Tape n) : ℝ) ≤
      (Fintype.card {t : Tape n // meets d (sample t)} : ℝ) :=
  (mul_le_mul_of_nonneg_right (by norm_num : ((3:ℝ)^10)⁻¹ ≤ 6 * ((3:ℝ)^11)⁻¹)
    (by positivity)).trans (success_six d hc)

/-- Failure bound in the form consumed by LRDiscovery.compressed_circuit. -/
theorem failure10 (d : Demand n)
    (hc : ∃ (s : Finset (Label n)) (w : Tape n), s.card ≤ 11 ∧
      ∀ t : Tape n, (∀ l ∈ s, t l = w l) → meets d (sample t)) :
    (Fintype.card {t : Tape n // ¬ meets d (sample t)} : ℝ) ≤
      (1 - ((3:ℝ)^10)⁻¹) * (Fintype.card (Tape n) : ℝ) := by
  have hle : Fintype.card {t : Tape n // meets d (sample t)} ≤ Fintype.card (Tape n) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  rw [Fintype.card_subtype_compl (fun t : Tape n => meets d (sample t)),
    Nat.cast_sub hle, sub_mul, one_mul]
  exact sub_le_sub_left (success10 d hc) _

#print axioms allowed_perm
#print axioms meets_perm
#print axioms extends_perm
#print axioms sample_perm
#print axioms constant_meets_all
#print axioms cylinder_two_colors
#print axioms cylinder_perm_unique
#print axioms six_count
#print axioms success_six
#print axioms success10
#print axioms failure10

end
end AxisRank.Sampler
