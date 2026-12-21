import GRecGrowth
import GLift
import GAssembleRows

namespace GQ.Rec
open Asymptotics Filter
open Q4 (binaryLog)
variable {q : ℕ}
section
variable {I J S : Type*} [DecidableEq I] [DecidableEq J]
theorem grid_update (e : I ≃ J) (x : Grid q J) (j : J) (a : Fin q) :
    Function.update x j a ∘ e = Function.update (x ∘ e) (e.symm j) a := by
  funext i
  by_cases hi : i = e.symm j
  · subst i; simp
  · have hij : e i ≠ j := fun he => hi (e.eq_symm_apply.mpr he)
    simp [Function.update_of_ne hi, Function.update_of_ne hij]

theorem lines_reindex [AddCommMonoid S] (e : I ≃ J) {f : Grid q I → S} (h : Lines f) :
    Lines (fun x : Grid q J => f (x ∘ e)) := by
  intro j x
  simp only [grid_update]
  exact h (e.symm j) (x ∘ e)

theorem circuit_reindex (e : I ≃ J) {f : Grid q I → ℚ} (h : Circuit f) :
    Circuit (fun x : Grid q J => f (x ∘ e)) := by
  refine ⟨lines_reindex e h.1, ?_, ?_⟩
  · intro hz
    apply h.2.1
    funext y
    simpa [Function.comp_def] using congrFun hz (y ∘ e.symm)
  · intro g hg hs
    obtain ⟨k,hk⟩ := h.2.2 _ (lines_reindex e.symm hg) (by
      intro y hy
      exact hs (y ∘ e.symm) (by simpa [Function.comp_def] using hy))
    refine ⟨k, fun x => ?_⟩
    simpa [Function.comp_def] using hk (x ∘ e)

theorem profile_reindex (e : I ≃ J) {f : Grid q I → ℤ} {m H : ℤ} (h : Profile m H f) :
    Profile m H (fun x : Grid q J => f (x ∘ e)) := by
  obtain ⟨hl,hc,hp,⟨a,ha⟩,⟨b,hb⟩,hs⟩ := h
  refine ⟨lines_reindex e hl, circuit_reindex e hc, ?_, ?_, ?_, fun x => hs _⟩
  · intro d hd
    apply hp d
    intro y
    simpa [Function.comp_def] using hd (y ∘ e.symm)
  · exact ⟨a ∘ e.symm, by simpa [Function.comp_def] using ha⟩
  · exact ⟨b ∘ e.symm, by simpa [Function.comp_def] using hb⟩
end

abbrev Ax (q n : ℕ) :=
  LiftAxes (Fin 4) (aRows q (n+1)) (aVars q (n+1) (n+2))

def cost (q : ℕ) := 15 + Nat.clog 2 (2*q) + Nat.clog 2 (3+3*q)

theorem cost_bound (q k : ℕ) :
    Fintype.card (Ax q (2^k-1)) ≤ cost q + 2*k := by
  have h : 1 ≤ (2 : ℕ)^k := Nat.one_le_pow _ _ (by decide)
  have h1 : Nat.clog 2 (aRows q (2^k-1+1)) ≤ k + Nat.clog 2 (2*q) := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
    rw [pow_add, aRows, Nat.sub_add_cancel h]
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) (2*q)))
    exact le_of_eq (by ring)
  have h2 : Nat.clog 2 (aVars q (2^k-1+1) (2^k-1+2)) ≤ k + Nat.clog 2 (3+3*q) := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
    rw [pow_add, aVars, Nat.sub_add_cancel h]
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) (3+3*q)))
    rw [Nat.mul_add,show 2^k * (3*q) = 3 * (2^k * q) by ring]
    omega
  unfold Ax LiftAxes cost
  rw [Fintype.card_sum, Fintype.card_fin, Q4.axes_card]
  omega

set_option synthInstance.maxSize 512
def Assembled (q : ℕ) : Prop := ∀ n : ℕ, ∃ f : Grid q (Ax q n) → ℤ,
  Profile ((r q : ℤ)*2^n) (((r q : ℤ)+1)*2^n) f

theorem attains_of_assembled (hq : 4 ≤ q) (hr : Assembled q) (D : ℕ) (hd : cost q ≤ D) :
    Attains q (critical q) D ((r q+1)*2^(2^((D-cost q)/2)-1 : ℕ)) := by
  let k := (D-cost q)/2
  let n := 2^k-1
  obtain ⟨f,hf⟩ := hr n
  have hdim : Fintype.card (Ax q n) ≤ D :=
    (cost_bound q k).trans (by unfold k; omega)
  have hh := profile_reindex (Fintype.equivFin (Ax q n)) hf
  obtain ⟨g,hg⟩ := pad_dimension (by omega) hh hdim
  refine ⟨(r q : ℤ)*2^n,g,mul_pos (r_pos hq) (pow_pos (by decide) _),?_,?_⟩
  · unfold critical
    push_cast
    change (r q : ℤ)*(((r q : ℤ)+1)*2^n) = ((r q : ℤ)+1)*((r q : ℤ)*2^n)
    ring
  · push_cast
    exact hg

theorem lower_of_assembled (hq : 4 ≤ q) (hr : Assembled q) (D : ℕ) (hd : cost q ≤ D) :
    2^(2^((D-cost q)/2) : ℕ) ≤ maxHeight q (critical q) D := by
  refine le_trans ?_ ((attains_of_assembled hq hr D hd).le_max (by omega))
  have h : 1 ≤ (2 : ℕ)^((D-cost q)/2) := Nat.one_le_pow _ _ (by decide)
  have hp : 2 ≤ r q+1 := by unfold r; omega
  refine le_trans ?_ (Nat.mul_le_mul_right _ hp)
  rw [← pow_succ', Nat.sub_add_cancel h]

theorem theta_of_assembled (hq : 4 ≤ q) (hr : Assembled q) :
    (fun D : ℕ => binaryLog (binaryLog (maxHeight q (critical q) D))) =Θ[atTop]
      (fun D : ℕ => (D : ℝ)) :=
  theta_of_lower (N := cost q) (lower_of_assembled hq hr)

#print axioms profile_reindex
#print axioms cost_bound
#print axioms attains_of_assembled
#print axioms lower_of_assembled
#print axioms theta_of_assembled
end GQ.Rec
