import D14CoeffBase
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

namespace GQ.Coeff
variable {V R q : ℕ} (N : Net V) (A : Fin R → Form V) (hq : 3 ≤ q)

noncomputable def idx (a : Form V) : Fin (Fintype.card N.wires) :=
  Fintype.equivFin N.wires (if h : a ∈ N.wires then ⟨a,h⟩ else ⟨0,N.zero⟩)

theorem idx_mem (a : Form V) (ha : a ∈ N.wires) :
    idx N a = Fintype.equivFin N.wires ⟨a,ha⟩ := by simp [idx,ha]

theorem idx_surj : Function.Surjective (idx N) := by
  intro i
  obtain ⟨⟨a,ha⟩,rfl⟩ := (Fintype.equivFin N.wires).surjective i
  exact ⟨a,idx_mem N a ha⟩

theorem idx_inj : Function.Injective (idx N ∘ unit) := by
  intro i j e
  simp only [Function.comp_apply,idx_mem N _ (N.inputs _),Equiv.apply_eq_iff_eq] at e
  have h := congrFun (congrArg Subtype.val e) i
  by_contra hn
  simp [unit,hn] at h

abbrev Rel (N : Net V) (R : ℕ) := Option (Fin R) ⊕ ↥N.gates

noncomputable def triple : Rel N R → Fin 3 → Option (Fin (Fintype.card N.wires) × Bool)
  | .inl none => ![some (idx N 0,true),none,none]
  | .inl (some i) => ![some (idx N (A i),true),none,none]
  | .inr g => ![some (idx N g.val.1,true),some (idx N g.val.2,true),
      some (idx N (g.val.1 + g.val.2),false)]

noncomputable def rows (N : Net V) (A : Fin R → Form V) (hq : 3 ≤ q)
    (i : Fin (Fintype.card (Rel N R))) (j : Fin q) :=
  Function.extend (Fin.castLE hq) (triple N A ((Fintype.equivFin _).symm i))
    (fun _ => none) j

theorem short (i : Fin (Fintype.card (Rel N R))) (j : Fin q) (hj : 3 ≤ j.val) :
    rows N A hq i j = none := by
  apply Function.extend_apply'
  rintro ⟨k,rfl⟩
  exact Nat.not_le_of_lt k.isLt hj

variable {S : Type} [AddCommGroup S]
theorem laws (z : Fin (Fintype.card N.wires) → S) : RowLaws (rows N A hq) z ↔
    z (idx N 0) = 0 ∧ (∀ i, z (idx N (A i)) = 0) ∧
    ∀ a c, (a,c) ∈ N.gates → z (idx N a) + z (idx N c) = z (idx N (a+c)) := by
  have he (i : Rel N R) :
      ∑ j, rowEval (rows N A hq (Fintype.equivFin _ i)) z j =
      ∑ j, rowEval (triple N A i) z j := by
    symm
    refine Fintype.sum_of_injective (Fin.castLE hq) (Fin.castLE_injective hq) _ _ ?_ ?_
    · intro t ht
      simp only [rows,rowEval,Function.extend_apply' _ _ _ ht]
    · intro t
      simp only [rows,rowEval,(Fin.castLE_injective hq).extend_apply,Equiv.symm_apply_apply]
  rw [RowLaws, (Fintype.equivFin (Rel N R)).surjective.forall]
  simp only [he,Fin.sum_univ_three]
  constructor
  · intro h
    refine ⟨?_,fun i => ?_,fun a c hc => ?_⟩
    · simpa [rowEval,triple] using h (.inl none)
    · simpa [rowEval,triple] using h (.inl (some i))
    · simpa [rowEval,triple,← sub_eq_add_neg,sub_eq_zero] using h (.inr ⟨(a,c),hc⟩)
  · rintro ⟨h0,hi,hg⟩ (_|⟨⟨a,c⟩,hc⟩)
    · rename_i o
      cases o <;> simp [rowEval,triple,h0,hi]
    · simp [rowEval,triple,hg a c hc]

def dot (x : Fin V → S) (a : Form V) := ∑ j, a j • x j

theorem dot_unit (x : Fin V → S) (j : Fin V) : dot x (unit j) = x j := by
  simp [dot,unit,Pi.single_apply,ite_smul]

theorem dot_add (x : Fin V → S) (a c : Form V) :
    dot x a + dot x c = dot x (a+c) := by
  simp [dot,add_zsmul,Finset.sum_add_distrib]

theorem forced (z : Fin (Fintype.card N.wires) → S) (hz : RowLaws (rows N A hq) z) :
    ∀ t ∈ N.wires, z (idx N t) = dot (z ∘ idx N ∘ unit) t := by
  obtain ⟨h0,_,hg⟩ := (laws N A hq z).mp hz
  exact N.uniq S (z ∘ idx N) (dot (z ∘ idx N ∘ unit)) (by simp [dot,h0])
    (fun j => (dot_unit (z ∘ idx N ∘ unit) j).symm) hg (fun a c _ => dot_add _ a c)

theorem lift_iff (hA : ∀ i, A i ∈ N.wires) (x : Fin V → S) :
    (∀ i, ∑ j, A i j • x j = 0) ↔
      ∃ z, RowLaws (rows N A hq) z ∧ z ∘ (idx N ∘ unit) = x := by
  constructor
  · intro hx
    let z := fun i => dot x ((Fintype.equivFin N.wires).symm i).val
    have he (a : Form V) (ha : a ∈ N.wires) : z (idx N a) = dot x a := by
      simp [z,idx_mem N a ha]
    refine ⟨z,(laws N A hq z).mpr ⟨?_,?_,?_⟩,?_⟩
    · rw [he _ N.zero]
      simp [dot]
    · intro i
      rw [he _ (hA i)]
      exact hx i
    · intro a c h
      obtain ⟨ha,hc,hac⟩ := N.closed a c h
      rw [he _ ha,he _ hc,he _ hac,dot_add]
    · funext j
      exact (he _ (N.inputs j)).trans (dot_unit x j)
  · rintro ⟨z,hz,rfl⟩ i
    exact (forced N A hq z hz _ (hA i)).symm.trans (((laws N A hq z).mp hz).2.1 i)
theorem compile {R V q : ℕ} (A : Fin R → Fin V → ℤ) (hq : 3 ≤ q) (b : ℕ)
    (hb : ∀ i j, (A i j).natAbs < 2^b) :
    ∃ (r v : ℕ) (row : Fin r → Fin q → Option (Fin v × Bool)) (read : Fin V → Fin v),
      r ≤ 1 + R * (1 + V * (2*b + 2)) ∧
      v ≤ 1 + V + R * (V * (2*b + 2)) ∧
      (∀ i (j : Fin q), 3 ≤ j.val → row i j = none) ∧
      Function.Injective read ∧
      ∀ (S : Type) [AddCommGroup S],
        (∀ x : Fin V → S, (∀ i, ∑ j, A i j • x j = 0) ↔
          ∃ z, RowLaws row z ∧ z ∘ read = x) ∧
        ∀ z w : Fin v → S, RowLaws row z → RowLaws row w → z ∘ read = w ∘ read → z = w := by
  obtain ⟨M,hM,hm⟩ := allWire (initial V) A b hb Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at hM
  obtain ⟨_,hw,hg⟩ := hM
  refine ⟨_,_,rows M A hq,idx M ∘ unit,?_,?_,short M A hq,idx_inj M,?_⟩
  · change M.gates.card ≤ 0 + R * (V * (2*b + 2)) at hg
    simp only [Rel,Fintype.card_sum,Fintype.card_option,Fintype.card_fin,Fintype.card_coe,
      Nat.mul_add R 1,mul_one]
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
#print axioms compile
end GQ.Coeff
