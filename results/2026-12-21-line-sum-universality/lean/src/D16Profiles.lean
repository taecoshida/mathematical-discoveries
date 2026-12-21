import D16Compiler
import D15ApplicationCount
import D15ApplicationPrime

namespace GQ.Profile
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

variable {q V : ℕ}


/-- One fixed set of probe cells, with a basis of free coordinates selected
by divisibility in each characteristic. -/
theorem diagonal_of_matrix (H : MatrixUniversal q) (d : Fin V → ℕ) :
    ∃ (D : ℕ) (M : Grid q (Fin D) → ℤ) (r : Fin V → Pres.Cell M),
      Function.Injective r ∧ ∀ (K : Type) [Field K],
      ∃ e : MaskSubmodule M K ≃ₗ[K] ({i : Fin V // ringChar K ∣ d i} → K),
        ∀ g i, e g i = g.val (r i.val).val := by
  obtain ⟨D,M,r,hr,h,_⟩ := H V V (diag d)
  refine ⟨D,M,r,hr,?_⟩
  intro K _
  let P := fun i => ringChar K ∣ d i
  let f : MaskSubmodule M K →ₗ[K] (Subtype P → K) :=
    { toFun := fun g i => g.val (r i.val).val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have eqn (x : Fin V → K) : (∀ i, ∑ j, diag d i j • x j = 0) ↔
      ∀ i, P i ∨ x i = 0 := by
    simp [diag,ite_smul,zsmul_eq_mul,mul_eq_zero,ringChar.spec,P]
  let y := fun (g : MaskSubmodule M K) (i : Fin V) => g.val (r i).val
  have law (g : MaskSubmodule M K) := (h K (y g)).2 g.val g.property.1 g.property.2 rfl
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have he : y a = y b := by
        funext i
        by_cases hi : P i
        · exact congrFun hab ⟨i,hi⟩
        · exact (((eqn _).mp (law a) i).resolve_left hi).trans
            (((eqn _).mp (law b) i).resolve_left hi).symm
      exact Subtype.ext (((h K (y a)).1.mp (law a)).unique
        ⟨a.property,rfl⟩ ⟨b.property,he.symm⟩)
    · intro z
      classical
      let x : Fin V → K := fun i => if hi : P i then z ⟨i,hi⟩ else 0
      have hx : ∀ i, P i ∨ x i = 0 := by
        intro i
        by_cases hi : P i <;> simp [x,hi]
      obtain ⟨g,⟨hg,hrg⟩,_⟩ := (h K x).1.mp ((eqn x).mpr hx)
      refine ⟨⟨g,hg⟩,?_⟩
      funext i
      exact (congrFun hrg i.val).trans (dite_eq_left i.property)
  exact ⟨LinearEquiv.ofBijective f hf,fun _ _ => rfl⟩

#print axioms diagonal_of_matrix
/-- The field nullity is an arbitrary nonnegative baseline plus an arbitrary
finite list of nonnegative jumps at primes. All extension fields are included. -/
theorem prescribed_nullity_of_matrix {q : ℕ} (H : MatrixUniversal q) (b : ℕ)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (m : ℕ → ℕ) :
    ∃ (D : ℕ) (M : Grid q (Fin D) → ℤ), ∀ (K : Type) [Field K],
      Module.finrank K (MaskSubmodule M K) =
      b + if ringChar K ∈ s then m (ringChar K) else 0 := by
  let I := Fin b ⊕ (Σ p : s, Fin (m p.val))
  let a : I → ℕ := Sum.elim (fun _ => 0) (fun t => t.fst.val)
  let e := (Fintype.equivFin I).symm
  obtain ⟨D,M,_,_,h⟩ := diagonal_of_matrix H (a ∘ e)
  refine ⟨D,M,?_⟩
  intro K _
  obtain ⟨E,_⟩ := h K
  have hp (p : s) : ringChar K ∣ p.val ↔ ringChar K = p.val :=
    (Nat.dvd_prime (hs _ p.property)).trans (or_iff_right (CharP.ringChar_ne_one (R:=K)))
  rw [E.finrank_eq,Module.finrank_pi,Fintype.card_subtype,Finset.card_filter]
  change (∑ i, if ringChar K ∣ a (e i) then 1 else 0) = _
  rw [e.sum_comp (fun i => if ringChar K ∣ a i then (1 : ℕ) else 0)]
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  simp only [a,Sum.elim_inl,Sum.elim_inr,dvd_zero,ite_true,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,hp,mul_ite,mul_zero]
  rw [Finset.univ_eq_attach,Finset.sum_attach s
    (fun p => if ringChar K = p then m p else 0),Finset.sum_ite_eq]

#print axioms prescribed_nullity_of_matrix
/-- A single mask realizes the prescribed count simultaneously for all
positive moduli, including composite moduli and all prime powers. -/
theorem modular_counts_of_matrix {q V : ℕ} (H : MatrixUniversal q) (d : Fin V → ℕ) :
    ∃ (D : ℕ) (M : Grid q (Fin D) → ℤ), ∀ (n : ℕ) [NeZero n],
      Nat.card (MaskSubmodule M (ZMod n)) = ∏ i, Nat.gcd n (d i) := by
  obtain ⟨D,M,r,_,h,_⟩ := H V V (diag d)
  refine ⟨D,M,?_⟩
  intro n _
  let A := fun i => {x : ZMod n // d i • x = 0}
  have eqn (x : Fin V → ZMod n) : (∀ i, ∑ j, diag d i j • x j = 0) ↔
      ∀ i, d i • x i = 0 := by
    simp [diag,ite_smul]
  let y := fun (g : MaskSubmodule M (ZMod n)) (i : Fin V) => g.val (r i).val
  have law (g : MaskSubmodule M (ZMod n)) := (h _ (y g)).2 g.val g.property.1 g.property.2 rfl
  let f : MaskSubmodule M (ZMod n) → ∀ i, A i :=
    fun g i => ⟨y g i,(eqn _).mp (law g) i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have he : y a = y b := funext fun i => congrArg Subtype.val (congrFun hab i)
      exact Subtype.ext (((h _ (y a)).1.mp (law a)).unique
        ⟨a.property,rfl⟩ ⟨b.property,he.symm⟩)
    · intro z
      let x := fun i => (z i).val
      obtain ⟨g,⟨hg,hrg⟩,_⟩ := (h _ x).1.mp ((eqn x).mpr fun i => (z i).property)
      exact ⟨⟨g,hg⟩,funext fun i => Subtype.ext (congrFun hrg i)⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf),Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  exact count_one n (d i)

#print axioms modular_counts_of_matrix
end GQ.Profile
