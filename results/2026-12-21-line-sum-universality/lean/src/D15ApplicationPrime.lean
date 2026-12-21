import D15Application

namespace GQ.Profile
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

/-- The field nullity is an arbitrary nonnegative baseline plus an arbitrary
finite list of nonnegative jumps at primes. All extension fields are included. -/
theorem prescribed_nullity_D15 {q : ℕ} (hq : 4 ≤ q) (b : ℕ)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (m : ℕ → ℕ) :
    ∃ (D : ℕ) (M : Grid q (Fin D) → ℤ), ∀ (K : Type) [Field K],
      Module.finrank K (MaskSubmodule M K) =
      b + if ringChar K ∈ s then m (ringChar K) else 0 := by
  let I := Fin b ⊕ (Σ p : s, Fin (m p.val))
  let a : I → ℕ := Sum.elim (fun _ => 0) (fun t => t.fst.val)
  let e := (Fintype.equivFin I).symm
  obtain ⟨D,M,_,_,_,h⟩ := diagonal hq (a ∘ e)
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

#print axioms prescribed_nullity_D15
end GQ.Profile
