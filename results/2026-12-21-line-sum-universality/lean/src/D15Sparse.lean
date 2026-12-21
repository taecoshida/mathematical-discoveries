import D14CoeffBits

namespace GQ.Coeff
open scoped BigOperators

def coeffCost (a : ℤ) : ℕ :=
  if a = 0 then 0 else 2 * Nat.clog 2 (a.natAbs + 1) + 2

def rowCost {V : ℕ} (a : Form V) : ℕ := ∑ j, coeffCost (a j)

def matrixCost {R V : ℕ} (A : Fin R → Form V) : ℕ := ∑ i, rowCost (A i)

/-- Skip zero coefficients, and use the bit width of each nonzero
coefficient instead of the maximum bit width of the entire matrix. -/
theorem rowWire_sparse {V : ℕ} (N : Net V) (a : Form V) (s : Finset (Fin V)) :
    ∃ M, Grow N M (∑ j ∈ s, coeffCost (a j)) ∧
      (∑ j ∈ s, a j • unit j) ∈ M.wires := by
  induction s using Finset.induction_on with
  | empty => exact ⟨N,stay _ _,by rw [Finset.sum_empty]; exact N.zero⟩
  | @insert j s hj ih =>
    obtain ⟨M,hM,hm⟩ := ih
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    by_cases hzero : a j = 0
    · simp only [coeffCost,hzero,ite_true,zero_add,zero_zsmul]
      exact ⟨M,hM,hm⟩
    · let b := Nat.clog 2 ((a j).natAbs+1)
      have hb : (a j).natAbs < 2^b := by
        have h := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
          (le_rfl : Nat.clog 2 ((a j).natAbs+1) ≤ b)
        exact Nat.lt_of_succ_le (by simpa [b] using h)
      obtain ⟨P,hP,hp⟩ := intWire M _ (M.inputs j) b _ hb
      obtain ⟨Q,hQ,hq⟩ := gate P _ _ _ (.inl ⟨hp,hP.1 hm,rfl⟩)
      refine ⟨Q,((hM.trans hP).trans hQ).mono ?_,hq⟩
      simp only [coeffCost,hzero,ite_false,b]
      omega

theorem allWire_sparse {R V : ℕ} (N : Net V) (A : Fin R → Form V)
    (s : Finset (Fin R)) :
    ∃ M, Grow N M (∑ i ∈ s, rowCost (A i)) ∧ ∀ i ∈ s, A i ∈ M.wires := by
  induction s using Finset.induction_on with
  | empty => exact ⟨N,stay _ _,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨M,hM,hm⟩ := ih
    obtain ⟨P,hP,hp⟩ := rowWire_sparse M (A i) Finset.univ
    have eq : (∑ j, A i j • unit j) = A i := by
      funext k
      rw [Finset.sum_apply]
      simp [unit,Pi.single_apply]
    rw [eq] at hp
    rw [Finset.sum_insert hi]
    refine ⟨P,(hM.trans hP).mono ?_,fun j hj => ?_⟩
    · unfold rowCost
      omega
    · rcases Finset.mem_insert.mp hj with rfl|h
      · exact hp
      · exact hP.1 (hm j h)

theorem compile_sparse {R V q : ℕ} (A : Fin R → Fin V → ℤ) (hq : 3 ≤ q) :
    ∃ (r v : ℕ) (row : Fin r → Fin q → Option (Fin v × Bool)) (read : Fin V → Fin v),
      r ≤ 1 + R + matrixCost A ∧ v ≤ 1 + V + matrixCost A ∧
      (∀ i (j : Fin q), 3 ≤ j.val → row i j = none) ∧ Function.Injective read ∧
      ∀ (S : Type) [AddCommGroup S],
        (∀ x : Fin V → S, (∀ i, ∑ j, A i j • x j = 0) ↔
          ∃ z, RowLaws row z ∧ z ∘ read = x) ∧
        ∀ z w : Fin v → S, RowLaws row z → RowLaws row w → z ∘ read = w ∘ read → z = w := by
  obtain ⟨M,hM,hm⟩ := allWire_sparse (initial V) A Finset.univ
  change Grow (initial V) M (matrixCost A) at hM
  obtain ⟨_,hw,hg⟩ := hM
  refine ⟨_,_,rows M A hq,idx M ∘ unit,?_,?_,short M A hq,idx_inj M,?_⟩
  · change M.gates.card ≤ 0 + matrixCost A at hg
    simp only [Rel,Fintype.card_sum,Fintype.card_option,Fintype.card_fin,Fintype.card_coe]
    omega
  · rw [Fintype.card_coe]
    have := initial_bound V
    omega
  · intro S _
    refine ⟨lift_iff M A hq (fun i => hm i (Finset.mem_univ _)),?_⟩
    intro z w hz hw e
    funext i
    obtain ⟨⟨a,ha⟩,rfl⟩ := (Fintype.equivFin M.wires).surjective i
    rw [← idx_mem M _ ha,forced M A hq z hz _ ha,forced M A hq w hw _ ha,e]

#print axioms compile_sparse
end GQ.Coeff
