import Extremizer

/-! Grid characterization of the extremal height below the smaller factor height. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace SquareHeight.Mixed.RatioTwo
open SquareHeight SquareHeight.Mixed
variable {H J d : Nat}

def GridFeasible (H J d : Nat) : Prop :=
  ∃ a : Vec (Col J), ∃ b : Vec (Col H),
    b (P H 1) = 0 ∧ 1 ≤ a (P J J) ∧ a (P J J) ≤ (d:Int) ∧
    ∀ i j, 1 ≤ i → i ≤ H → 1 ≤ j → j ≤ J →
      ((i:Int)*a (P J j)+b (P H i)*(j:Int)).natAbs ≤ d

theorem grid_iff (hH : 1 ≤ H) (hHJ : H ≤ J) (hd : d < H) :
    Attains (mixKer (family H) (family J)) d ↔ GridFeasible H J d := by
  constructor
  · rintro ⟨X,hX,nX,bX⟩
    obtain ⟨a,b,hb,ha,he⟩ := mixed_normalize
      (family_generated (H := H)) (family_generated (H := J))
      (gen_P (H := H) (i := 1) (by omega) (by omega)) hX
    have ba : Bdd a d := fun j => by rw [ha]; exact bX _
    have aJ := top_ne_general hH hHJ hd nX bX he
    have hg : ∀ i j, 1 ≤ i → i ≤ H → 1 ≤ j → j ≤ J →
        ((i:Int)*a (P J j)+b (P H i)*(j:Int)).natAbs ≤ d := by
      intro i j hi hiH hj hjJ
      have hh := bX (P H i,P J j)
      rw [he,gen_P hi hiH,gen_P hj hjJ] at hh
      exact hh
    have ht := ba (P J J)
    by_cases hp : 0 < a (P J J)
    · exact ⟨a,b,hb,by omega,by omega,hg⟩
    · refine ⟨fun j => -a j,fun i => -b i,by simp [hb],by dsimp; omega,
        by dsimp; omega,?_⟩
      intro i j hi hiH hj hjJ
      dsimp
      rw [Int.mul_neg,Int.neg_mul,←Int.neg_add,Int.natAbs_neg]
      exact hg i j hi hiH hj hjJ
  · rintro ⟨a,b,hb,atop,_,hg⟩
    let f := fun x => -signedGrid b x
    let g := signedGrid a
    let X := roundedCross f g (gen H) (gen J)
    have hx : mixKer (family H) (family J) X := rounded_mem family_mem family_mem f g
    refine ⟨X,hx,?_,?_⟩
    · refine ⟨(P H 1,P J J),?_⟩
      dsimp [X, roundedCross, f,g]
      have hh : gen H (P H 1) = 1 := gen_P (by omega) (by omega)
      have hj : gen J (P J J) = (J:Int) := gen_P (by omega) (by omega)
      rw [hh,hj]
      have h1 : signedGrid b 1 = 0 := by
        simp [signedGrid,hb]
      have h2 : signedGrid a (J:Int) = a (P J J) := by
        have hj0 : (J:Int) ≠ 0 := by omega
        have hjp : ¬(J:Int) < 0 := by omega
        simp only [signedGrid,ite_eq_right hj0,ite_eq_right hjp,Int.natAbs_natCast]
      rw [h1,h2]
      simp
      omega
    · intro ij
      dsimp [X,roundedCross,f,g]
      rw [Int.neg_mul,Int.sub_neg]
      exact grid_bound hg (gen H ij.1) (gen J ij.2)
        (gen_bound hH ij.1) (gen_bound (by omega) ij.2)

end SquareHeight.Mixed.RatioTwo
#print axioms SquareHeight.Mixed.RatioTwo.grid_iff
