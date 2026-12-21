import AxisColor

namespace AxisRank
open Label
variable {n : ℕ} {R : Type*} [CommRing R]

theorem rowSet_sum (w : Label n → R) (r : Row n) (A : Finset (Label n))
    (hA : (A : Set (Label n)) = rowSet r) : ∑ l ∈ A, w l = sums w r := by
  classical
  have h3 (x y z : Label n) (h : (A : Set (Label n)) = {x,y,z}) (hxy : x ≠ y)
      (hxz : x ≠ z) (hyz : y ≠ z) : ∑ l ∈ A, w l = w x + w y + w z := by
    have : A = {x,y,z} := Finset.coe_injective (by simpa using h)
    rw [this]
    simp [hxy, hxz, hyz, add_assoc]
  cases r with
  | baseE =>
    have : A = {vertex none, extra, pair 0 false, pair 0 true} :=
      Finset.coe_injective (by simpa [rowSet] using hA)
    rw [this]
    simp [sums, add_assoc]
  | _ => exact h3 _ _ _ hA (by simp) (by simp) (by simp)

theorem squareSet_sum (w : Label n → R) (e : Edge n) (A : Finset (Label n))
    (hA : (A : Set (Label n)) = squareSet e) :
    ∑ l ∈ A, w l = w (vertex e.val.1) + w (vertex e.val.2) +
                   w (arm e) + w (arm (reverse e)) := by
  classical
  have h : e ≠ reverse e := fun he => e.property (congrArg (fun f : Edge n => f.val.1) he)
  have : A = {vertex e.val.1, vertex e.val.2, arm e, arm (reverse e)} :=
    Finset.coe_injective (by simpa [squareSet] using hA)
  rw [this]
  simp [e.property, h, add_assoc]

#print axioms rowSet_sum
#print axioms squareSet_sum
end AxisRank
