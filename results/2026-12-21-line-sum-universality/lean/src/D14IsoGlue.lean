import D14IsoLocal
namespace Q4
open Finset
open scoped BigOperators
section
variable {I : Type*} [DecidableEq I]
theorem layer_decompose_ring {A : Type*} [CommRing A] {F H : Grid I → ℤ} {g : Grid (Option I) → A}
    (hg : Lines g) (hs : Supported (layer F H) g) :
    ∃ f h : Grid I → A, Lines f ∧ Lines h ∧ Supported F f ∧ Supported H h ∧
      (∀ x, F x = H x → f x = h x) ∧ g = layer f h := by
  let f : Grid I → A := fun x => g (extend x 0)
  let h : Grid I → A := fun x => - g (extend x 1)
  have hfl : Lines f := slice_lines g hg 0
  have hhl : Lines h := by
    intro j x
    have hh := slice_lines g hg 1 j x
    dsimp [h]
    rw [← neg_add, ← neg_add, ← neg_add, hh, neg_zero]
  have hfs : Supported F f := by
    intro x hx
    dsimp [f]
    apply hs
    simpa using hx
  have hhs : Supported H h := by
    intro x hx
    dsimp [h]
    rw [hs _ (by simp [hx]), neg_zero]
  have hz3 (x : Grid I) : g (extend x 3) = 0 := hs _ (layer_three F H x)
  have hz2 (x : Grid I) : g (extend x 2) = h x - f x := by
    have hg' := hg none (extend x 0)
    simp only [update_none, restrict_extend, hz3, add_zero] at hg'
    dsimp [f, h]
    exact (eq_neg_of_add_eq_zero_right hg').trans (by abel)
  refine ⟨f, h, hfl, hhl, hfs, hhs, ?_, ?_⟩
  · intro x hx
    have h0 := hs (extend x 2) (by simp [hx])
    rw [hz2] at h0
    exact sub_eq_zero.mp h0 |>.symm
  · funext p
    rw [← extend_restrict p]
    generalize p none = a
    fin_cases a
    · simp [f]
    · simp [h]
    · change g (extend (restrict p) 2) = layer f h (extend (restrict p) 2)
      rw [hz2, layer_two]
    · change g (extend (restrict p) 3) = layer f h (extend (restrict p) 3)
      rw [hz3, layer_three]


end
section
variable {I K R A : Type*} [DecidableEq I] [Fintype K] [CommRing R] [CommRing A]
noncomputable def splitPartRing (f : K → Grid I → R) (g : Grid I → A) (k : K) (x : Grid I) : A := by
  classical
  exact if f k x = 0 then 0 else g x

omit [DecidableEq I] [Fintype K] in theorem split_supported_ring (f : K → Grid I → R) (g : Grid I → A) (k : K) :
    Supported (f k) (splitPartRing f g k) := by
  classical
  intro x hx
  simp [splitPartRing,hx]

theorem split_lines_ring (f : K → Grid I → R) (g : Grid I → A)
    (hsep : ∀ k l, k ≠ l → LineSeparated (f k) (f l))
    (hg : Lines g) (hs : Supported (fun x => ∑ l, f l x) g) (k : K) :
    Lines (splitPartRing f g k) := by
  classical
  intro j x
  by_cases h : ∃ a : Fin 4, f k (Function.update x j a) ≠ 0
  · obtain ⟨a,ha⟩ := h
    have he (b : Fin 4) : splitPartRing f g k (Function.update x j b) =
        g (Function.update x j b) := by
      by_cases hb : f k (Function.update x j b) = 0
      · have hz : ∀ l, f l (Function.update x j b) = 0 := by
          intro l
          by_cases hkl : k = l
          · subst l; exact hb
          · exact (hsep k l hkl j x a b).resolve_left ha
        have hgz : g (Function.update x j b) = 0 :=
          hs _ (Finset.sum_eq_zero (fun l _ => hz l))
        simp [splitPartRing,hb,hgz]
      · simp [splitPartRing,hb]
    simp only [he]
    exact hg j x
  · push Not at h
    simp [splitPartRing,h]

theorem split_sum_ring [Nonempty I] (f : K → Grid I → R) (g : Grid I → A)
    (hsep : ∀ k l, k ≠ l → LineSeparated (f k) (f l))
    (hs : Supported (fun x => ∑ l, f l x) g) :
    ∀ x, (∑ k, splitPartRing f g k x) = g x := by
  classical
  intro x
  by_cases h : ∃ k, f k x ≠ 0
  · obtain ⟨k,hk⟩ := h
    have he : (∑ l, splitPartRing f g l x) = splitPartRing f g k x := by
      apply Finset.sum_eq_single k
      · intro l _ hl
        have hz := (separated_point (hsep k l (Ne.symm hl)) x).resolve_left hk
        simp [splitPartRing,hz]
      · simp
    rw [he]
    simp [splitPartRing,hk]
  · push Not at h
    have hz : g x = 0 := hs x (Finset.sum_eq_zero (fun l _ => h l))
    simp [splitPartRing,h,hz]


end
section
variable {I K L R S A : Type*} [DecidableEq I] [Nonempty I] [Fintype K] [Fintype L] [CommRing A]
theorem split_match_ring [CommRing R] [CommRing S]
    {F : K → Grid I → R} {H : L → Grid I → S}
    {g h : Grid I → A}
    (hF : ∀ k l, k ≠ l → LineSeparated (F k) (F l))
    (hH : ∀ k l, k ≠ l → LineSeparated (H k) (H l))
    (hm : ∀ x, (∑ k, F k x) ≠ 0 → (∑ l, H l x) ≠ 0 → g x = h x)
    (k : K) (l : L) (x : Grid I) (hf : F k x ≠ 0) (hh : H l x ≠ 0) :
    splitPartRing F g k x = splitPartRing H h l x := by
  have hfs : (∑ j, F j x) ≠ 0 := by
    rw [separated_sum_at_nonzero hF k x hf]
    exact hf
  have hhs : (∑ j, H j x) ≠ 0 := by
    rw [separated_sum_at_nonzero hH l x hh]
    exact hh
  classical
  simpa [splitPartRing,hf,hh] using hm x hfs hhs


end
#print axioms layer_decompose_ring
#print axioms split_lines_ring
end Q4
