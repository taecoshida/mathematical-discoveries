import QRoutingBase
import QProduct

namespace Q4
open Finset
open scoped BigOperators

variable {A : Type*} [CommRing A] [NoZeroDivisors A] [Nontrivial A]

theorem box_ne_zero_iff {I : Type*} [Fintype I] {lo hi x : Grid I} :
    (box lo hi x : A) ≠ 0 ↔ InBox lo hi x := by
  rw [ne_eq, box_zero]
  classical
  constructor
  · intro h i
    by_contra hn
    push Not at hn
    exact h ⟨i,hn⟩
  · rintro h ⟨i,h₁,h₂⟩
    exact (h i).elim h₁ h₂

theorem twoMasks_disjoint {I : Type*} {lo hi lo' hi' x : Grid I} (h : TwoMasks lo hi lo' hi')
    (hx : InBox lo hi x) (hx' : InBox lo' hi' x) : False := by
  obtain ⟨i,j,hij,hi,hj⟩ := h
  exact hi _ (hx i) (hx' i)

theorem twoMasks_no_line {I : Type*} [DecidableEq I] {lo hi lo' hi' : Grid I}
    (h : TwoMasks lo hi lo' hi') (j : I) (x : Grid I) (a b : Fin 4) :
    InBox lo hi (Function.update x j a) → InBox lo' hi' (Function.update x j b) → False := by
  intro ha hb
  obtain ⟨i,k,hik,hi,hk⟩ := h
  by_cases hj : i = j
  · have hkj : k ≠ j := by intro e; exact hik (hj.trans e.symm)
    exact hk _ (by simpa only [Function.update_of_ne hkj] using ha k)
      (by simpa only [Function.update_of_ne hkj] using hb k)
  · exact hi _ (by simpa only [Function.update_of_ne hj] using ha i)
      (by simpa only [Function.update_of_ne hj] using hb i)

omit [NoZeroDivisors A] in
theorem box_pair_overlap {I : Type*} [Fintype I] {l₁ h₁ l₂ h₂ x y : Grid I}
    (_hx₁ : InBox l₁ h₁ x) (hx₂ : InBox l₂ h₂ x)
    (_hy₁ : InBox l₁ h₁ y) (hy₂ : InBox l₂ h₂ y)
    (hf : ∀ i, (l₁ i = l₂ i ∧ h₁ i = h₂ i) ∨ x i = y i) :
    (box l₁ h₁ x : A) * box l₂ h₂ x = box l₁ h₁ y * box l₂ h₂ y := by
  simp only [box, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rcases hf i with ⟨a,b⟩|he
  · rw [a,b]
    have hpx : (pair (l₂ i) (h₂ i) (x i) : A) ≠ 0 := by
      rcases hx₂ i with h | h <;> rw [h] <;> unfold pair <;> split_ifs <;> simp_all
    have hpy : (pair (l₂ i) (h₂ i) (y i) : A) ≠ 0 := by
      rcases hy₂ i with h | h <;> rw [h] <;> unfold pair <;> split_ifs <;> simp_all
    rw [pair_mul_pair hpx, pair_mul_pair hpy]
  · rw [he]

variable {R V : ℕ}

omit [NoZeroDivisors A] [Nontrivial A] in
theorem h_rmeet_sign (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool) :
    (box (hlo r v j) (hhi r v j b) (rmeet r v j) : A) = 1 := box_at_lo _ _

omit [NoZeroDivisors A] [Nontrivial A] in
theorem h_vmeet_sign (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool) :
    (box (hlo r v j) (hhi r v j b) (vmeet r v j b) : A) = 1 := by
  unfold box
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
  have hb₁ : (∏ i : Fin (Nat.clog 2 R+1), (pair (hlo r v j (Sum.inl (Sum.inl i))) (hhi r v j b (Sum.inl (Sum.inl i))) (vmeet r v j b (Sum.inl (Sum.inl i))) : A)) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    exact pair_lo _ _
  have hb₂ : (∏ i : Fin (Nat.clog 2 V+1), (pair (hlo r v j (Sum.inl (Sum.inr i))) (hhi r v j b (Sum.inl (Sum.inr i))) (vmeet r v j b (Sum.inl (Sum.inr i))) : A)) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    exact pair_lo _ _
  have hb₃ : (∏ i : Fin 3, (pair (hlo r v j (Sum.inr (Sum.inl i))) (hhi r v j b (Sum.inr (Sum.inl i))) (vmeet r v j b (Sum.inr (Sum.inl i))) : A)) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    exact pair_lo _ _
  rw [hb₁,hb₂,hb₃,Fin.prod_univ_two]
  have h₀ : vmeet r v j b (Sum.inr (Sum.inr 0)) = hhi r v j b (Sum.inr (Sum.inr 0)) := rfl
  have h₁ : vmeet r v j b (Sum.inr (Sum.inr 1)) = hhi r v j b (Sum.inr (Sum.inr 1)) := rfl
  rw [h₀,h₁,pair_hi (h_ne r v j b _),pair_hi (h_ne r v j b _)]
  ring

omit [NoZeroDivisors A] in
theorem hr_sign {r : Fin R} {v : Fin V} {j : Fin 4} {b : Bool} {x : Grid (Addr R V)}
    (hh : InBox (hlo r v j) (hhi r v j b) x) (hr : InBox (rlo r) (rhi r) x) :
    (box (rlo r) (rhi r) x : A) * box (hlo r v j) (hhi r v j b) x =
    box (rlo r) (rhi r) (rmeet r v j) := by
  rw [box_pair_overlap hr hh (rmeet_r r v j) (rmeet_h r v j b) (hr_fixed hh hr),h_rmeet_sign,mul_one]

omit [NoZeroDivisors A] in
theorem hv_sign {r : Fin R} {v : Fin V} {j : Fin 4} {b : Bool} {x : Grid (Addr R V)}
    (hh : InBox (hlo r v j) (hhi r v j b) x) (hv : InBox (vlo v) (vhi v) x) :
    (box (vlo v) (vhi v) x : A) * box (hlo r v j) (hhi r v j b) x =
    box (vlo v) (vhi v) (vmeet r v j b) := by
  rw [box_pair_overlap hv hh (vmeet_v r v j b) (vmeet_h r v j b) (hv_fixed hh hv),h_vmeet_sign,mul_one]

theorem vmeet_update (r : Fin R) (v : Fin V) (j : Fin 4) :
    vmeet r v j true = Function.update (vmeet r v j false) (Sum.inr (Sum.inr 1)) 3 := by
  funext i
  rcases i with (i|i)|(i|i)
  · rfl
  · rfl
  · rfl
  · fin_cases i <;> rfl

theorem vmeet_update_false (r : Fin R) (v : Fin V) (j : Fin 4) :
    vmeet r v j false = Function.update (vmeet r v j false) (Sum.inr (Sum.inr 1)) 2 := by
  funext i
  rcases i with (i|i)|(i|i)
  · rfl
  · rfl
  · rfl
  · fin_cases i <;> rfl

omit [NoZeroDivisors A] [Nontrivial A] in
theorem vmeet_flip (r : Fin R) (v : Fin V) (j : Fin 4) :
    (box (vlo v) (vhi v) (vmeet r v j true) : A) =
      -(box (vlo v) (vhi v) (vmeet r v j false) : A) := by
  rw [vmeet_update,box_update]
  conv_rhs => rw [vmeet_update_false r v j, box_update]
  change (-1 : A) * _ = -(1 * _)
  ring

#print axioms r_ne
#print axioms v_ne
#print axioms h_ne
#print axioms rr_sep
#print axioms vv_sep
#print axioms rv_sep
#print axioms hh_sep
#print axioms hr_eq
#print axioms hv_eq
#print axioms rmeet_r
#print axioms vmeet_v
#print axioms hr_sign
#print axioms hv_sign
#print axioms vmeet_flip
#print axioms h_vmeet_sign
#print axioms twoMasks_no_line
#print axioms addr_card

end Q4
