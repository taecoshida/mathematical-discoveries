import EvenClass

/-! Complete exact universal maximum for arbitrary positive factor heights. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace SquareHeight.Mixed.RatioTwo
open SquareHeight SquareHeight.Mixed

theorem odd_adjacent_height (L : Nat) (hL : 2 ≤ L) :
    IsHeight (mixKer (family L) (family (2*L+1))) L := by
  obtain ⟨d,hd,hl,hu⟩ := gap_at_most_one (H := L) (J := 2*L+1) hL (by omega)
  have hU : simpleUpper L (2*L+1)=L := by unfold simpleUpper; omega
  rw [hU] at hl hu
  have heq : d=L := by
    by_cases h : d<L
    · have hd' : d=L-1 := by omega
      have hf := (grid_iff (H := L) (J := 2*L+1) (d := d) (by omega) (by omega) h).mp hd.1
      rw [hd'] at hf
      exact False.elim (odd_adjacent_no_grid L hL hf)
    · omega
  simpa only [heq] using hd

theorem odd_or_far_height {H J : Nat} (hH : 2 ≤ H) (hHJ : H≤J)
    (h : J%2=1 ∨ 2*H<J) :
    IsHeight (mixKer (family H) (family J)) (simpleUpper H J) := by
  obtain ⟨d,hd,hl,hu⟩ := gap_at_most_one hH hHJ
  let U := simpleUpper H J
  have hUH : U≤H := Nat.min_le_left _ _
  have hUJ : 2*U+1≤J := by
    have hU₂ : U≤J/2 := Nat.min_le_right _ _
    rcases h with h | h <;> omega
  have heq : d=U := by
    by_cases h : 2≤U
    · have hv := odd_adjacent_height U h
      have hh := extremizer_monotone (h := U) (j := 2*U+1) (H := H) (J := J)
        (by omega) (by omega) hUH hUJ hHJ hv hd
      omega
    · have hp := height_positive hd
      omega
  simpa only [heq] using hd

def evenGap (H L : Nat) : Prop :=
  (L%2=1 ∧ 4*H≤5*L) ∨ (L%3=0 ∧ H=L)

instance (H L : Nat) : Decidable (evenGap H L) := by
  unfold evenGap
  infer_instance

def evenValue (H L : Nat) : Nat :=
  if evenGap H L then L-1 else L

theorem even_height {H L : Nat} (hH : 2≤H) (hLH : L≤H) (hHJ : H≤2*L) :
    IsHeight (mixKer (family H) (family (2*L))) (evenValue H L) := by
  obtain ⟨d,hd,hl,hu⟩ := gap_at_most_one (H := H) (J := 2*L) hH hHJ
  have hU : simpleUpper H (2*L)=L := by unfold simpleUpper; omega
  rw [hU] at hl hu
  have hLpos : 1≤L := by omega
  by_cases hL : 2≤L
  · by_cases hEq : H=L
    · subst H
      have hval : evenValue L L=ratioValue L := by
        unfold evenValue ratioValue evenGap
        split <;> split <;> omega
      rw [hval]
      exact ratio_two_exact L hL
    · have hlt : L<H := by omega
      have heq : d=evenValue H L := by
        unfold evenValue evenGap
        split
        · rename_i h
          have hh : L%2=1 ∧ 4*H≤5*L := by omega
          have hf := even_odd_sufficient L H hL hh.1 hLH hh.2
          have hw := (grid_iff (H := H) (J := 2*L) (d := L-1) (by omega) hHJ (by omega)).mpr hf
          have hup := hd.2 _ hw
          omega
        · rename_i h
          by_cases hsmall : d<L
          · have hd' : d=L-1 := by omega
            have hf := (grid_iff (H := H) (J := 2*L) (d := d) (by omega) hHJ (by omega)).mp hd.1
            rw [hd'] at hf
            have hh := even_strict_necessary L H hL hlt hf
            omega
          · omega
      simpa only [heq] using hd
  · have hp := height_positive hd
    have heq : d=evenValue H L := by unfold evenValue evenGap; split <;> omega
    simpa only [heq] using hd

def optimalHeight (H J : Nat) : Nat :=
  if H=1 then 1
  else if J%2=0 ∧ J≤2*H then evenValue H (J/2)
  else simpleUpper H J

theorem complete_classification (H J : Nat) (hH : 1≤H) (hHJ : H≤J) :
    IsHeight (mixKer (family H) (family J)) (optimalHeight H J) := by
  unfold optimalHeight
  split
  · rename_i h
    exact mixed_boundary (family H) (family J)
      (family_height (by omega)) (family_height (by omega)) (Or.inl h)
  · rename_i h
    split
    · rename_i he
      have hJJ : J=2*(J/2) := by omega
      have hv := even_height (H := H) (L := J/2) (by omega) (by omega) (by omega)
      rw [←hJJ] at hv
      exact hv
    · rename_i he
      apply odd_or_far_height (by omega) hHJ
      omega

theorem exact_universal_maximum (H J : Nat) (hH : 1≤H) (hHJ : H≤J) :
    Binary (family H) ∧ Binary (family J) ∧
    IsHeight (ker (family H)) H ∧ IsHeight (ker (family J)) J ∧
    IsHeight (mixKer (family H) (family J)) (optimalHeight H J) ∧
    ∀ (m n p q : Nat) (A : Mat m n) (B : Mat p q),
      IsHeight (ker A) H → IsHeight (ker B) J →
      ∃ d, IsHeight (mixKer A B) d ∧ d≤optimalHeight H J := by
  have hd := complete_classification H J hH hHJ
  exact ⟨family_binary H,family_binary J,family_height hH,family_height (by omega),hd,
    fun _ _ _ _ A B ha hb => extremizer_transfer A B ha hb hH hHJ hd⟩

end SquareHeight.Mixed.RatioTwo

#print axioms SquareHeight.Mixed.RatioTwo.odd_adjacent_height
#print axioms SquareHeight.Mixed.RatioTwo.odd_or_far_height
#print axioms SquareHeight.Mixed.RatioTwo.even_height
#print axioms SquareHeight.Mixed.RatioTwo.complete_classification
#print axioms SquareHeight.Mixed.RatioTwo.exact_universal_maximum

#print SquareHeight.Mixed.RatioTwo.evenGap
#print SquareHeight.Mixed.RatioTwo.optimalHeight
#check SquareHeight.Mixed.RatioTwo.exact_universal_maximum
