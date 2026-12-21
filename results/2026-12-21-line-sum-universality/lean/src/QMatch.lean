import QSplit
import QLayer
namespace Q4
open Finset
open scoped BigOperators

variable {I K L Y R S : Type*} [DecidableEq I] [Nonempty I]
  [Fintype K] [Fintype L]

theorem split_match [CommRing R] [CommRing S]
    {F : K → Grid I → R} {H : L → Grid I → S}
    {g h : Grid I → ℚ}
    (hF : ∀ k l, k ≠ l → LineSeparated (F k) (F l))
    (hH : ∀ k l, k ≠ l → LineSeparated (H k) (H l))
    (hm : ∀ x, (∑ k, F k x) ≠ 0 → (∑ l, H l x) ≠ 0 → g x = h x)
    (k : K) (l : L) (x : Grid I) (hf : F k x ≠ 0) (hh : H l x ≠ 0) :
    splitPart F g k x = splitPart H h l x := by
  have hfs : (∑ j, F j x) ≠ 0 := by
    rw [separated_sum_at_nonzero hF k x hf]
    exact hf
  have hhs : (∑ j, H j x) ≠ 0 := by
    rw [separated_sum_at_nonzero hH l x hh]
    exact hh
  classical
  simpa [splitPart,hf,hh] using hm x hfs hhs

theorem separated_sum_overlap [CommRing R]
    {F : K → Grid I → R} {H : L → Grid I → R}
    (hF : ∀ k l, k ≠ l → LineSeparated (F k) (F l))
    (hH : ∀ k l, k ≠ l → LineSeparated (H k) (H l))
    (hm : ∀ k l x, F k x ≠ 0 → H l x ≠ 0 → F k x = H l x)
    (x : Grid I) (hf : (∑ k, F k x) ≠ 0) (hh : (∑ l, H l x) ≠ 0) :
    (∑ k, F k x) = ∑ l, H l x := by
  classical
  have hk : ∃ k, F k x ≠ 0 := by
    by_contra! h
    exact hf (Finset.sum_eq_zero (fun k _ => h k))
  have hl : ∃ l, H l x ≠ 0 := by
    by_contra! h
    exact hh (Finset.sum_eq_zero (fun l _ => h l))
  obtain ⟨k,hk⟩ := hk
  obtain ⟨l,hl⟩ := hl
  rw [separated_sum_at_nonzero hF k x hk, separated_sum_at_nonzero hH l x hl]
  exact hm k l x hk hl

omit [DecidableEq I] [Nonempty I] [Fintype L] in theorem cast_sum_fun
    (F : K → Grid I → ℤ) :
    (fun x => ((∑ k, F k x : ℤ) : ℚ)) = fun x => ∑ k, (F k x : ℚ) := by
  funext x
  exact_mod_cast (rfl : (∑ k, F k x) = ∑ k, F k x)

omit [Nonempty I] [Fintype K] [Fintype L] in theorem lineSeparated_cast
    {f g : Grid I → ℤ} (hs : LineSeparated f g) :
    LineSeparated (fun x => (f x : ℚ)) (fun x => (g x : ℚ)) := by
  intro j x a b
  simpa only [Int.cast_eq_zero] using hs j x a b

omit [Nonempty I] [Fintype K] [Fintype L] in theorem lines_cast
    {f : Grid I → ℤ} (h : Lines f) :
    Lines (fun x => (f x : ℚ)) := by
  intro j x
  dsimp
  exact_mod_cast h j x

omit [Fintype L] in theorem separated_sum_values
    {F : K → Grid I → ℤ} {w : Y → ℤ}
    (hsep : ∀ k l, k ≠ l → LineSeparated (F k) (F l))
    (hvals : ∀ k x, F k x = 0 ∨ ∃ y, |F k x| = |w y|) :
    ∀ x, (∑ k, F k x) = 0 ∨ ∃ y, |∑ k, F k x| = |w y| := by
  intro x
  classical
  by_cases h : ∃ k, F k x ≠ 0
  · obtain ⟨k,hk⟩ := h
    rw [separated_sum_at_nonzero hsep k x hk]
    exact hvals k x
  · left
    push Not at h
    exact Finset.sum_eq_zero (fun k _ => h k)

omit [Fintype L] in theorem separated_sum_magnitudes
    {F : K → Grid I → ℤ} {w : Y → ℤ}
    (hsep : ∀ k l, k ≠ l → LineSeparated (F k) (F l))
    (hvals : ∀ k x, F k x = 0 ∨ ∃ y, |F k x| = |w y|)
    (hw : ∀ y, w y ≠ 0)
    (hattain : ∀ y, ∃ k x, |F k x| = |w y|) :
    Magnitudes (fun x => ∑ k, F k x) w := by
  refine ⟨separated_sum_values hsep hvals, ?_⟩
  intro y
  obtain ⟨k,x,hx⟩ := hattain y
  have hn : F k x ≠ 0 := by
    intro hf
    rw [hf, abs_zero, eq_comm, abs_eq_zero] at hx
    exact hw y hx
  refine ⟨x, ?_⟩
  change |∑ k, F k x| = |w y|
  rw [separated_sum_at_nonzero hsep k x hn, hx]

theorem separated_layer_circuit
    {F : K → Grid I → ℚ} {H : L → Grid I → ℚ}
    (hFl : ∀ k, Lines (F k)) (hHl : ∀ l, Lines (H l))
    (hF : ∀ k l, k ≠ l → LineSeparated (F k) (F l))
    (hH : ∀ k l, k ≠ l → LineSeparated (H k) (H l))
    (hn : ∃ k x, F k x ≠ 0)
    (href : ∀ k l x, F k x ≠ 0 → H l x ≠ 0 → F k x = H l x)
    (hcomp : ∀ (f : K → Grid I → ℚ) (h : L → Grid I → ℚ),
      (∀ k, Lines (f k)) → (∀ l, Lines (h l)) →
      (∀ k, Supported (F k) (f k)) → (∀ l, Supported (H l) (h l)) →
      (∀ k l x, F k x ≠ 0 → H l x ≠ 0 → f k x = h l x) →
      ∃ c : ℚ, (∀ k x, f k x = c * F k x) ∧ (∀ l x, h l x = c * H l x)) :
    Circuit (layer (fun x => ∑ k, F k x) (fun x => ∑ l, H l x)) := by
  apply layer_circuit (separated_sum_lines F hFl) (separated_sum_lines H hHl)
  · intro hzero
    obtain ⟨k,x,hk⟩ := hn
    have hx := congrFun hzero x
    rw [separated_sum_at_nonzero hF k x hk] at hx
    exact hk hx
  · exact separated_sum_overlap hF hH href
  · intro g h hg hh hgs hhs hm
    obtain ⟨c,hc,hd⟩ := hcomp (splitPart F g) (splitPart H h)
      (split_lines F g hF hg hgs) (split_lines H h hH hh hhs)
      (split_supported F g) (split_supported H h) (split_match hF hH hm)
    refine ⟨c, ?_, ?_⟩
    · intro x
      rw [← split_sum F g hF hgs x, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => hc k x)
    · intro x
      rw [← split_sum H h hH hhs x, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun l _ => hd l x)

#print axioms split_match
#print axioms separated_sum_overlap
#print axioms cast_sum_fun
#print axioms lineSeparated_cast
#print axioms lines_cast
#print axioms separated_sum_values
#print axioms separated_sum_magnitudes
#print axioms separated_layer_circuit
end Q4
