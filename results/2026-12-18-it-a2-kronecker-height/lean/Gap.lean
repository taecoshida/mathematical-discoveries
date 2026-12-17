import RatioExact

/-! Monotonicity in both heights and the optimal gap of at most one. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace SquareHeight.Mixed.RatioTwo
open SquareHeight SquareHeight.Mixed

theorem grid_restrict {H J h j d : Nat} (hh : 1 ≤ h) (hhj : h ≤ j)
    (hhH : h ≤ H) (hjJ : j ≤ J) (hd : d < h)
    (hf : GridFeasible H J d) : GridFeasible h j d := by
  obtain ⟨a,b,hb,ht,_,hg⟩ := hf
  let a' := fun c : Col j => signedGrid a (gen j c)
  let b' := fun c : Col h => signedGrid b (gen h c)
  have hv (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ j) :
      a' (P j i) = a (P J i) := by
    dsimp [a']
    rw [gen_P hi hi']
    simp [signedGrid, show i ≠ 0 by omega, show ¬ (i:Int) < 0 by omega]
  have hw (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ h) :
      b' (P h i) = b (P H i) := by
    dsimp [b']
    rw [gen_P hi hi']
    simp [signedGrid, show i ≠ 0 by omega, show ¬ (i:Int) < 0 by omega]
  have hb' : b' (P h 1) = 0 := by rw [hw 1 (by omega) hh,hb]
  have hg' (i l : Nat) (hi : 1 ≤ i) (hih : i ≤ h) (hl : 1 ≤ l) (hlj : l ≤ j) :
      ((i:Int)*a' (P j l)+b' (P h i)*(l:Int)).natAbs ≤ d := by
    rw [hv l hl hlj,hw i hi hih]
    exact hg i l hi (by omega) hl (by omega)
  have ha' : a' (P j j) ≠ 0 := by
    intro he
    have haz : a (P J j) = 0 := by rw [hv j (by omega) (by omega)] at he; exact he
    have hB : b (P H h) = 0 := by
      have he' := hg h j hh hhH (by omega) hjJ
      rw [haz,Int.mul_zero,Int.zero_add,Int.mul_comm] at he'
      apply short_multiple (x := (j:Int))
      omega
    have ht' := hg h J hh hhH (by omega) (by omega)
    rw [hB,Int.zero_mul,Int.add_zero] at ht'
    have hh' : a (P J J) = 0 := by
      apply short_multiple (x := (h:Int))
      omega
    omega
  have ht' : (a' (P j j)).natAbs ≤ d := by
    have he := hg' 1 j (by omega) hh (by omega) (by omega)
    simpa [hb'] using he
  by_cases hp : 0 < a' (P j j)
  · exact ⟨a',b',hb',by omega,by omega,hg'⟩
  · refine ⟨fun c => -a' c,fun c => -b' c,by simp [hb'],by dsimp; omega,
      by dsimp; omega,?_⟩
    intro i l hi hih hl hlj
    dsimp
    rw [Int.mul_neg,Int.neg_mul,←Int.neg_add,Int.natAbs_neg]
    exact hg' i l hi hih hl hlj

theorem extremizer_monotone {H J h j d e : Nat}
    (hh : 1 ≤ h) (hhj : h ≤ j) (hhH : h ≤ H) (hjJ : j ≤ J) (hHJ : H ≤ J)
    (hs : IsHeight (mixKer (family h) (family j)) e)
    (hl : IsHeight (mixKer (family H) (family J)) d) : e ≤ d := by
  by_cases hsmall : d < h
  · have hf := (grid_iff (H := H) (J := J) (d := d) (by omega) hHJ (by omega)).mp hl.1
    exact hs.2 d ((grid_iff hh hhj hsmall).mpr (grid_restrict hh hhj hhH hjJ hsmall hf))
  · have ha := family_height (H := h) hh
    have hb := family_height (H := j) (by omega)
    obtain ⟨_,_,⟨j₀,_⟩,_⟩ := hb.1
    have hu := hs.2 h (left_witness (family h) (family j) ha j₀)
    omega

def simpleUpper (H J : Nat) : Nat := min H (J/2)

theorem gap_at_most_one {H J : Nat} (hH : 2 ≤ H) (hHJ : H ≤ J) :
    ∃ d, IsHeight (mixKer (family H) (family J)) d ∧
      simpleUpper H J - 1 ≤ d ∧ d ≤ simpleUpper H J := by
  have ha := family_height (H := H) (by omega)
  have hb := family_height (H := J) (by omega)
  obtain ⟨d,hd,hup⟩ := mixed_bound (family H) (family J) ha hb hH (by omega)
  have hu : d ≤ simpleUpper H J := by
    simpa [simpleUpper, Nat.min_eq_left hHJ, Nat.max_eq_right hHJ] using hup
  let U := simpleUpper H J
  have hUH : U ≤ H := Nat.min_le_left _ _
  have hUJ : 2*U ≤ J := by
    have hh : U ≤ J/2 := Nat.min_le_right H (J/2)
    omega
  refine ⟨d,hd,?_,hu⟩
  change U-1 ≤ d
  by_cases hU : 2 ≤ U
  · have hr := ratio_two_exact U hU
    have he := extremizer_monotone (h := U) (j := 2*U) (H := H) (J := J)
      (by omega) (by omega) hUH hUJ hHJ hr hd
    unfold ratioValue at he
    split at he <;> omega
  · omega

theorem gap_two_values {H J : Nat} (hH : 2 ≤ H) (hHJ : H ≤ J) :
    ∃ d, IsHeight (mixKer (family H) (family J)) d ∧
      (d = simpleUpper H J-1 ∨ d = simpleUpper H J) ∧
      ∀ (m n p q : Nat) (A : Mat m n) (B : Mat p q),
        IsHeight (ker A) H → IsHeight (ker B) J →
        ∃ e, IsHeight (mixKer A B) e ∧ e ≤ d := by
  obtain ⟨d,hd,hl,hu⟩ := gap_at_most_one hH hHJ
  exact ⟨d,hd,by omega,fun _ _ _ _ A B ha hb =>
    extremizer_transfer A B ha hb (by omega) hHJ hd⟩

end SquareHeight.Mixed.RatioTwo

#print axioms SquareHeight.Mixed.RatioTwo.grid_restrict
#print axioms SquareHeight.Mixed.RatioTwo.extremizer_monotone
#print axioms SquareHeight.Mixed.RatioTwo.gap_at_most_one
#print axioms SquareHeight.Mixed.RatioTwo.gap_two_values
