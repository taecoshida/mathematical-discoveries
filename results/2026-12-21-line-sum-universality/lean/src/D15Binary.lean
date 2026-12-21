import GSupportLower
import D14SmithMask

namespace GQ
variable {d : ℕ} {G : Type} [AddCommGroup G]

/-- Over any additive group a nonzero binary line-zero array has no zeros. -/
theorem binary_full_support (g : Grid 2 (Fin d) → G) (hl : Lines g) (hn : g ≠ 0) :
    ∀ x, g x ≠ 0 := by
  classical
  have h := hl.support_lower hn
  rw [Fintype.card_fin] at h
  have hc : (Finset.univ.filter fun x => g x ≠ 0).card =
      (Finset.univ : Finset (Grid 2 (Fin d))).card := by
    have hle := Finset.card_filter_le (s := (Finset.univ : Finset (Grid 2 (Fin d)))) (p := fun x => g x ≠ 0)
    have huv : (Finset.univ : Finset (Grid 2 (Fin d))).card = 2^d := by simp [Grid]
    omega
  have he := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hc.ge
  intro x
  have hx : x ∈ Finset.univ.filter (fun x => g x ≠ 0) := by rw [he]; exact Finset.mem_univ _
  exact (Finset.mem_filter.mp hx).2

theorem binary_mask_proper (M : Grid 2 (Fin d) → ℤ) (hm : ∃ x, M x = 0)
    (g : Grid 2 (Fin d) → G) (hl : Lines g) (hs : Q4.Supported M g) : g = 0 := by
  by_contra hn
  obtain ⟨x,hx⟩ := hm
  exact binary_full_support g hl hn x (hs x hx)

theorem binary_read_injective (x : Grid 2 (Fin d)) :
    Function.Injective (fun g : {f : Grid 2 (Fin d) → G // Lines f} => g.val x) := by
  intro g h he
  apply Subtype.ext
  have hl : Lines (g.val - h.val) := by
    intro i y
    simp only [Pi.sub_apply,Finset.sum_sub_distrib,g.property i y,h.property i y,sub_zero]
  have hz : g.val - h.val = 0 :=
    binary_mask_proper (fun y => if y = x then 0 else 1) (by exact ⟨x,by simp⟩) _ hl
      (fun y hy => by
        have hxy : y = x := by simpa using hy
        subst y
        exact sub_eq_zero.mpr he)
  exact sub_eq_zero.mp hz

#print axioms binary_full_support
#print axioms binary_read_injective
end GQ
