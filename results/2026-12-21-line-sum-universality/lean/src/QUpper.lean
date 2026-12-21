import QCore
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Fintype.Perm

/-! Integer determinant bounds for primitive circuits on the entire quaternary grid.
No restriction on the shape, size or value ratios of the support is used. -/
namespace Q4.CircuitUpper
open Matrix Finset
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Select equations with nonzero determinant, by replacing the rows of the
identity one at a time. If all possible replacements at a row were singular,
the corresponding cofactor column would be a nonzero common nullvector. -/
theorem select_rows (P : (X → ℤ) → Prop)
    (h : ∀ g : X → ℤ, (∀ r, P r → r ⬝ᵥ g = 0) → g = 0)
    (s : Finset X) :
    ∃ A : Matrix X X ℤ, A.det ≠ 0 ∧ ∀ i ∈ s, P (A i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨A,hA,hP⟩ := ih
    have he : ∃ r, P r ∧ (A.updateRow i r).det ≠ 0 := by
      by_contra! hn
      have hz : A.adjugateᵀ i = 0 := by
        apply h
        intro r hr
        rw [dotProduct_comm, adjugate_transpose]
        change (Aᵀ.adjugate *ᵥ r) i = 0
        rw [← cramer_eq_adjugate_mulVec, cramer_transpose_apply]
        exact hn r hr
      apply hA
      rw [det_eq_sum_mul_adjugate_row A i]
      change A i ⬝ᵥ A.adjugateᵀ i = 0
      rw [hz, dotProduct_zero]
    obtain ⟨r,hr,hd⟩ := he
    refine ⟨_, hd, fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · rwa [updateRow_self]
    · rw [updateRow_ne (show j ≠ i from fun e => hi (e ▸ hj))]
      exact hP j hj

/-- Primitivity converts entrywise divisibility of the image into divisibility
of the determinant itself. -/
theorem dvd_det {f : X → ℤ} {a : ℤ} (A : Matrix X X ℤ)
    (hp : ∀ d : ℤ, (∀ i, d ∣ f i) → IsUnit d)
    (ha : ∀ i, a ∣ A i ⬝ᵥ f) : a ∣ A.det := by
  have hg := hp (univ.gcd f) (fun i => Finset.gcd_dvd (mem_univ i))
  have h : a ∣ univ.gcd (fun i => A.det * f i) := by
    apply Finset.dvd_gcd
    intro i _
    have he : A.adjugate *ᵥ (A *ᵥ f) = A.det • f := by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    change a ∣ (A.det • f) i
    rw [← he]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (ha j) _
  rw [Finset.gcd_mul_left, hg.dvd_mul_right] at h
  exact h.trans (normalize_associated A.det).dvd

/-- Bounding the permanent by the product of row sums keeps the base
constant for the sparse line constraints. -/
theorem det_sparse (A : Matrix X X ℤ) (hb : ∀ i, ∑ j, |A i j| ≤ 4) :
    |A.det| ≤ (4:ℤ) ^ Fintype.card X := by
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
    _ ≤ ∏ _i : X, (4:ℤ) := prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      (fun i _ => hb i)
    _ = _ := by simp

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev C := Fin 4

def small (r : X → ℤ) : Prop := ∑ j, |r j| ≤ 4

theorem single_small (x : X) : small (Pi.single x 1) := by
  simp [small, Pi.single_apply, abs_ite]

theorem line_small (x y z t : X) :
    small (Pi.single x 1 + Pi.single y 1 + Pi.single z 1 + Pi.single t 1) := by
  have hh (j : X) :
      |(Pi.single x 1 + Pi.single y 1 + Pi.single z 1 + Pi.single t 1 : X → ℤ) j| =
      (if j = x then (1:ℤ) else 0) + (if j = y then 1 else 0) + (if j = z then 1 else 0) +
        (if j = t then 1 else 0) := by
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> decide
  unfold small
  simp_rw [hh, sum_add_distrib]
  simp

/-- Single-coordinate pins and ordinary axis lines are sufficient to
annihilate every competitor after fixing one nonzero coordinate. -/
theorem pinned {f : (I → C) → ℤ} (hc : Circuit (fun x => (f x : ℚ)))
    {x : I → C} (hx : f x ≠ 0) (g : (I → C) → ℤ)
    (hg : ∀ r, small r ∧ f x ∣ r ⬝ᵥ f → r ⬝ᵥ g = 0) : g = 0 := by
  have hsingle (y) (hy : f x ∣ f y) : g y = 0 := by
    simpa only [single_dotProduct, one_mul] using
      hg _ ⟨single_small y, by simpa only [single_dotProduct, one_mul] using hy⟩
  have hl : Lines (fun y => (g y : ℚ)) := by
    intro j y
    let p := fun t : C => Function.update y j t
    have hf : f (p 0) + f (p 1) + f (p 2) + f (p 3) = 0 := by
      apply @Int.cast_injective ℚ _ _
      rw [Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_zero]
      exact hc.1 j y
    have hs := line_small (p 0) (p 1) (p 2) (p 3)
    have h := hg _ ⟨hs, by simp only [add_dotProduct, single_dotProduct, one_mul, hf, dvd_zero]⟩
    simp only [add_dotProduct, single_dotProduct, one_mul] at h
    change (g (p 0):ℚ) + g (p 1) + g (p 2) + g (p 3) = 0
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

theorem witness {f : (I → C) → ℤ} (hc : Circuit (fun x => (f x : ℚ)))
    (hp : ∀ a : ℤ, (∀ i, a ∣ f i) → IsUnit a) {x : I → C} (hx : f x ≠ 0) :
    ∃ A : Matrix (I → C) (I → C) ℤ, |f x| ≤ |A.det| ∧ ∀ i, small (A i) := by
  obtain ⟨A,hA,h⟩ := select_rows _ (pinned hc hx) univ
  have hd := dvd_det A hp (fun i => (h i (mem_univ i)).2)
  refine ⟨A, ?_, fun i => (h i (mem_univ i)).1⟩
  simpa using (Int.ofNat_le.mpr (Int.natAbs_le_of_dvd_ne_zero hd hA))

end Q4.CircuitUpper

namespace Q4
open CircuitUpper
variable {d : ℕ} {f : (Fin d → Fin 4) → ℤ}

theorem Circuit.height_le (hc : Circuit (fun x => (f x : ℚ)))
    (hp : ∀ a : ℤ, (∀ i, a ∣ f i) → IsUnit a) (x) : |f x| ≤ (4:ℤ) ^ (4^d : ℕ) := by
  by_cases hx : f x = 0
  · rw [hx, abs_zero]
    exact pow_nonneg (by decide) _
  obtain ⟨A,hA,h⟩ := witness hc hp hx
  apply hA.trans
  simpa [Fintype.card_fun, C] using det_sparse A (fun i => h i)


theorem Profile.height_le {m H : ℤ} (hf : Profile m H f) (x) :
    |f x| ≤ (4:ℤ) ^ (4^d : ℕ) :=
  hf.2.1.height_le hf.2.2.1 x

#print axioms CircuitUpper.select_rows
#print axioms CircuitUpper.dvd_det
#print axioms CircuitUpper.det_sparse
#print axioms CircuitUpper.pinned
#print axioms CircuitUpper.witness
#print axioms Circuit.height_le
#print axioms Profile.height_le
end Q4
