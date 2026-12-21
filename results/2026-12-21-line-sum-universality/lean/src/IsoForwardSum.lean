import IsoForwardLocal
namespace Q4.Iso
variable {V : ℕ} {K : Type} [Fintype K]

theorem Slot.zero {f : Fam V} (h : Slot f) (hz : f ℤ (fun _ => 1) = 0)
    (S : Type) [CommRing S] (y : Fin V → S) : f S y = 0 := by
  rcases h with h | ⟨v,h|h⟩
  · exact h S y
  · simp [h] at hz
  · simp [h] at hz

theorem slot_sum_at (f : K → Fam V) (hs : ∀ k, Slot (f k))
    (hd : ∀ k l, k ≠ l → f k ℤ (fun _ => 1) = 0 ∨ f l ℤ (fun _ => 1) = 0)
    (k : K) (hn : f k ℤ (fun _ => 1) ≠ 0)
    (S : Type) [CommRing S] (y : Fin V → S) : (∑ l, f l S y) = f k S y := by
  apply Finset.sum_eq_single k
  · intro l _ hl
    exact (hs l).zero ((hd k l (Ne.symm hl)).resolve_left hn) S y
  · simp

theorem slot_sum (f : K → Fam V) (hs : ∀ k, Slot (f k))
    (hd : ∀ k l, k ≠ l → f k ℤ (fun _ => 1) = 0 ∨ f l ℤ (fun _ => 1) = 0) :
    Slot (fun S _ y => ∑ k, f k S y) := by
  by_cases h : ∃ k, f k ℤ (fun _ => 1) ≠ 0
  · obtain ⟨k,hk⟩ := h
    have he : (fun (S : Type) [CommRing S] (y : Fin V → S) => ∑ l, f l S y) = f k := by
      funext S _ y; exact slot_sum_at f hs hd k hk S y
    rw [he]; exact hs k
  · push Not at h
    left; intro S _ y; exact Finset.sum_eq_zero (fun k _ => (hs k).zero (h k) S y)

theorem slot_sub {f g : Fam V} (hf : Slot f) (hg : Slot g)
    (hm : ∀ w : Fin V → ℤ, f ℤ w ≠ 0 → g ℤ w ≠ 0 → f ℤ w = g ℤ w) :
    Slot (fun S _ y => f S y - g S y) := by
  rcases hf with hf|⟨v,hf⟩
  · simpa only [hf,zero_sub] using hg.neg
  rcases hg with hg|⟨u,hg⟩
  · simpa only [hg,sub_zero] using (show Slot f from .inr ⟨v,hf⟩)
  have h := hm (fun i => if i = v then 1 else 2)
  left; intro S _ y
  rcases hf with hf|hf <;> rcases hg with hg|hg <;>
    simp [hf,hg] at h ⊢ <;> by_cases e : u = v <;> simp [e] at h ⊢
end Q4.Iso
