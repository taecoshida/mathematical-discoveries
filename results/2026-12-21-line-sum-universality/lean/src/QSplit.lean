import QCore
namespace Q4
open Finset
open scoped BigOperators

variable {I K R S : Type*} [DecidableEq I]

def LineSeparated [Zero R] [Zero S] (f : Grid I → R) (g : Grid I → S) : Prop :=
  ∀ (j : I) (x : Grid I) (a b : Fin 4),
    f (Function.update x j a) = 0 ∨ g (Function.update x j b) = 0

theorem separator_of_two_axes [Zero R] [Zero S] {f : Grid I → R} {g : Grid I → S}
    (h : ∀ x y, f x ≠ 0 → g y ≠ 0 → ∃ i j : I, i ≠ j ∧ x i ≠ y i ∧ x j ≠ y j) :
    LineSeparated f g := by
  intro j x a b
  by_cases hf : f (Function.update x j a) = 0
  · exact Or.inl hf
  · right
    by_contra hg
    obtain ⟨i,k,hik,hi,hk⟩ := h _ _ hf hg
    have p : i = j := by
      by_contra hne
      simp [Function.update_of_ne hne] at hi
    have q : k = j := by
      by_contra hne
      simp [Function.update_of_ne hne] at hk
    exact hik (p.trans q.symm)

theorem separated_point [Nonempty I] [Zero R] [Zero S]
    {f : Grid I → R} {g : Grid I → S} (h : LineSeparated f g) (x : Grid I) :
    f x = 0 ∨ g x = 0 := by
  obtain ⟨j⟩ := ‹Nonempty I›
  simpa [Function.update_eq_self] using h j x (x j) (x j)

variable [Fintype K] [CommRing R]

theorem separated_sum_lines (f : K → Grid I → R) (hf : ∀ k, Lines (f k)) :
    Lines (fun x => ∑ k, f k x) := by
  intro j x
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero (fun k _ => hf k j x)

theorem separated_sum_at_nonzero [Nonempty I]
    {f : K → Grid I → R}
    (hsep : ∀ k l, k ≠ l → LineSeparated (f k) (f l))
    (k : K) (x : Grid I) (hk : f k x ≠ 0) :
    ∑ l, f l x = f k x := by
  apply Finset.sum_eq_single k
  · intro b _ hb
    exact (separated_point (hsep k b (Ne.symm hb)) x).resolve_left hk
  · simp

noncomputable def splitPart (f : K → Grid I → R) (g : Grid I → ℚ) (k : K) (x : Grid I) : ℚ := by
  classical
  exact if f k x = 0 then 0 else g x

omit [DecidableEq I] [Fintype K] in theorem split_supported (f : K → Grid I → R) (g : Grid I → ℚ) (k : K) :
    Supported (f k) (splitPart f g k) := by
  classical
  intro x hx
  simp [splitPart,hx]

theorem split_lines (f : K → Grid I → R) (g : Grid I → ℚ)
    (hsep : ∀ k l, k ≠ l → LineSeparated (f k) (f l))
    (hg : Lines g) (hs : Supported (fun x => ∑ l, f l x) g) (k : K) :
    Lines (splitPart f g k) := by
  classical
  intro j x
  by_cases h : ∃ a : Fin 4, f k (Function.update x j a) ≠ 0
  · obtain ⟨a,ha⟩ := h
    have he (b : Fin 4) : splitPart f g k (Function.update x j b) =
        g (Function.update x j b) := by
      by_cases hb : f k (Function.update x j b) = 0
      · have hz : ∀ l, f l (Function.update x j b) = 0 := by
          intro l
          by_cases hkl : k = l
          · subst l; exact hb
          · exact (hsep k l hkl j x a b).resolve_left ha
        have hgz : g (Function.update x j b) = 0 :=
          hs _ (Finset.sum_eq_zero (fun l _ => hz l))
        simp [splitPart,hb,hgz]
      · simp [splitPart,hb]
    simp only [he]
    exact hg j x
  · push Not at h
    simp [splitPart,h]

theorem split_sum [Nonempty I] (f : K → Grid I → R) (g : Grid I → ℚ)
    (hsep : ∀ k l, k ≠ l → LineSeparated (f k) (f l))
    (hs : Supported (fun x => ∑ l, f l x) g) :
    ∀ x, (∑ k, splitPart f g k x) = g x := by
  classical
  intro x
  by_cases h : ∃ k, f k x ≠ 0
  · obtain ⟨k,hk⟩ := h
    have he : (∑ l, splitPart f g l x) = splitPart f g k x := by
      apply Finset.sum_eq_single k
      · intro l _ hl
        have hz := (separated_point (hsep k l (Ne.symm hl)) x).resolve_left hk
        simp [splitPart,hz]
      · simp
    rw [he]
    simp [splitPart,hk]
  · push Not at h
    have hz : g x = 0 := hs x (Finset.sum_eq_zero (fun l _ => h l))
    simp [splitPart,h,hz]

end Q4
