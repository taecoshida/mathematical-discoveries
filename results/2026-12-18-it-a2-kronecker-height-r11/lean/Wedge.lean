import IT_A2_Blind
/-!
  Post-freeze corollary. In the normalised one-generator case a shortest
  tensor-kernel vector can always be chosen among the alternating ones.
-/
set_option autoImplicit false
namespace SquareHeight
variable {m n H d : Nat}

def AlternatingRange (u : Vec (Fin n)) : Condition (Fin n × Fin n) :=
  fun X => ∃ v, X = wedge u v

theorem min_is_wedge {A : Mat m n} {u : Vec (Fin n)} {z p : Fin n}
    (hu : ker A u) (hg : Generated A u z)
    (hz : u z = 1) (hp : u p = (H:Int)) (bu : Bdd u H) (h2 : 2 ≤ H)
    (hd : IsHeight (sqKer A) d) :
    IsHeight (AlternatingRange u) d := by
  constructor
  · by_cases h : 2*d < H
    · obtain ⟨X,hX,nX,bX⟩ := hd.1
      exact ⟨X,small_skew hg hp hX bX h,nX,bX⟩
    · let v := fun j => half (u j)
      refine ⟨wedge u v, ⟨v,rfl⟩, ⟨(z,p),?_⟩, ?_⟩
      · change u z * half (u p) - half (u z) * u p ≠ 0
        rw [hz,hp,Int.one_mul,show half 1 = 0 from rfl,Int.zero_mul]
        unfold half
        split <;> omega
      · intro q
        exact Nat.le_trans (det_bound _ _ (bu q.1) (bu q.2)) (by omega)
  · rintro b ⟨X, ⟨v,rfl⟩, nv, bv⟩
    exact hd.2 b ⟨_,wedge_mem hu v,nv,bv⟩

end SquareHeight
#check SquareHeight.min_is_wedge
#print axioms SquareHeight.min_is_wedge

