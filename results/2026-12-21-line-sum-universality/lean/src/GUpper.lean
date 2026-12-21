import GCore
import QUpper

namespace GQ.CircuitUpper
open Matrix Finset
open Q4.CircuitUpper
variable {X : Type*} [Fintype X] [DecidableEq X] {q : ℕ}

/-- Bounding the permanent by the product of row sums keeps the base
constant for the sparse line constraints. -/
theorem det_sparse (A : Matrix X X ℤ) (hb : ∀ i, ∑ j, |A i j| ≤ (q : ℤ)) :
    |A.det| ≤ (q:ℤ) ^ Fintype.card X := by
  rw [← det_transpose A, det_apply']
  apply (abs_sum_le_sum_abs _ _).trans
  let w := fun e : X → X => ∏ i, |A i (e i)|
  let φ : Equiv.Perm X ↪ (X → X) :=
    ⟨fun σ => σ, fun _ _ h => Equiv.ext (congrFun h)⟩
  calc
    _ = ∑ e ∈ univ.map φ, w e := by
      rw [sum_map]
      refine sum_congr rfl fun σ _ => ?_
      rw [abs_mul, Int.cast_id, Finset.abs_prod]
      have h : |(↑(Equiv.Perm.sign σ) : ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
      rw [h, one_mul]
      rfl
    _ ≤ ∑ e, w e := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => prod_nonneg fun _ _ => abs_nonneg _)
    _ = ∏ i, ∑ j, |A i j| := (Fintype.prod_sum (fun i j => |A i j|)).symm
    _ ≤ ∏ _i : X, (q:ℤ) := prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      (fun i _ => hb i)
    _ = _ := by simp

variable {I : Type*} [Fintype I] [DecidableEq I]


def small (q : ℕ) (r : X → ℤ) : Prop := ∑ j, |r j| ≤ (q : ℤ)

theorem single_small (hq : 1 ≤ q) (x : X) : small q (Pi.single x 1) := by
  simp [small, Pi.single_apply, abs_ite, hq]

theorem line_small (p : Fin q → X) :
    small q (∑ i, Pi.single (p i) 1) := by
  unfold small
  simp only [Finset.sum_apply]
  apply (sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)).trans
  rw [sum_comm]
  simp [Pi.single_apply, abs_ite]

/-- Single-coordinate pins and ordinary axis lines are sufficient to
annihilate every competitor after fixing one nonzero coordinate. -/
theorem pinned (hq : 1 ≤ q) {f : (I → Fin q) → ℤ} (hc : Circuit (fun x => (f x : ℚ)))
    {x : I → Fin q} (hx : f x ≠ 0) (g : (I → Fin q) → ℤ)
    (hg : ∀ r, small q r ∧ f x ∣ r ⬝ᵥ f → r ⬝ᵥ g = 0) : g = 0 := by
  have hsingle (y) (hy : f x ∣ f y) : g y = 0 := by
    simpa only [single_dotProduct, one_mul] using
      hg _ ⟨single_small hq y, by simpa only [single_dotProduct, one_mul] using hy⟩
  have hl : Lines (fun y => (g y : ℚ)) := by
    intro j y
    let p := fun t : Fin q => Function.update y j t

    have hf : ∑ i, f (p i) = 0 := by
      apply @Int.cast_injective ℚ _ _
      rw [Int.cast_sum, Int.cast_zero]
      exact hc.1 j y
    have hs := line_small p
    have h := hg _ ⟨hs, by simp only [sum_dotProduct, single_dotProduct, one_mul, hf, dvd_zero]⟩
    simp only [sum_dotProduct, single_dotProduct, one_mul] at h
    change ∑ i, (g (p i):ℚ) = 0
    exact_mod_cast h
  obtain ⟨k,hk⟩ := hc.2.2 _ hl (by
    intro y hy
    have hz : f y = 0 := Int.cast_eq_zero.mp hy
    change (g y : ℚ) = 0
    exact_mod_cast hsingle y (by rw [hz]; exact dvd_zero _))
  have hk0 : k = 0 := by
    have hh := hk x
    rw [hsingle x dvd_rfl, Int.cast_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right (Int.cast_ne_zero.mpr hx)
  funext y
  have h := hk y
  rw [hk0, zero_mul] at h
  exact_mod_cast h

theorem witness (hq : 1 ≤ q) {f : (I → Fin q) → ℤ} (hc : Circuit (fun x => (f x : ℚ)))
    (hp : ∀ a : ℤ, (∀ i, a ∣ f i) → IsUnit a) {x : I → Fin q} (hx : f x ≠ 0) :
    ∃ A : Matrix (I → Fin q) (I → Fin q) ℤ, |f x| ≤ |A.det| ∧ ∀ i, small q (A i) := by
  obtain ⟨A,hA,h⟩ := select_rows _ (pinned hq hc hx) univ
  have hd := dvd_det A hp (fun i => (h i (mem_univ i)).2)
  refine ⟨A, ?_, fun i => (h i (mem_univ i)).1⟩
  simpa using (Int.ofNat_le.mpr (Int.natAbs_le_of_dvd_ne_zero hd hA))

end GQ.CircuitUpper

namespace GQ
open CircuitUpper
variable {q d : ℕ} {f : (Fin d → Fin q) → ℤ}

theorem Circuit.height_le (hq : 1 ≤ q) (hc : Circuit (fun x => (f x : ℚ)))
    (hp : ∀ a : ℤ, (∀ i, a ∣ f i) → IsUnit a) (x) : |f x| ≤ (q:ℤ) ^ (q^d : ℕ) := by
  by_cases hx : f x = 0
  · rw [hx, abs_zero]
    exact pow_nonneg (Int.natCast_nonneg _) _
  obtain ⟨A,hA,h⟩ := witness hq hc hp hx
  apply hA.trans
  simpa [Fintype.card_fun] using det_sparse (q := q) A (fun i => h i)


theorem Profile.height_le (hq : 1 ≤ q) {m H : ℤ} (hf : Profile m H f) (x) :
    |f x| ≤ (q:ℤ) ^ (q^d : ℕ) :=
  hf.2.1.height_le hq hf.2.2.1 x

#print axioms CircuitUpper.det_sparse
#print axioms CircuitUpper.pinned
#print axioms CircuitUpper.witness
#print axioms Circuit.height_le
#print axioms Profile.height_le
end GQ
