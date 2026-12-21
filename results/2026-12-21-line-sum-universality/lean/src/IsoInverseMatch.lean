import QProbe
import QConcreteOverlap
import QConcreteLocal

namespace Q4
variable {R V : ℕ} {row : RowMap R V} {w : Fin V → ℤ}

theorem iso_matched (hw : ∀ v, w v ≠ 0)
    (f : Fin R ⊕ Fin V → Grid (CAxes R V) → ℚ)
    (h : Fin R × Fin 4 → Grid (CAxes R V) → ℚ)
    (hfl : ∀ k, Lines (f k)) (hhl : ∀ e, Lines (h e))
    (hfs : ∀ k, Supported (fComp row w k) (f k))
    (hhs : ∀ e, Supported (hComp row w e) (h e))
    (hmatch : ∀ k e x, fComp row w k x ≠ 0 → hComp row w e x ≠ 0 → f k x = h e x) :
    ∃ y : Fin V → ℚ, RowLaws row y ∧ f = fComp row y ∧ h = hComp row y := by
  classical
  choose z hz using fun r => rowTensor_span r (rowEval (row r) w) _ (hfl (.inl r)) (hfs (.inl r))
  choose y hy using fun v => concrete_var_span row w v _ (hfl (.inr v))
    (fun x hx => hfs (.inr v) x (mul_eq_zero_of_right _ hx))
  choose t ht using fun e => concrete_wire_span row w e _ (hhl e)
    (fun x hx => hhs e x (mul_eq_zero_of_right _ hx))
  simp only [concreteData] at hy ht
  have active (r : Fin R) (j : Fin 4) (v : Fin V) (b : Bool) (he : row r j = some (v,b)) :
      z r j = (if b then y v else -y v) ∧ t (r,j) = y v := by
    obtain ⟨p,q,hrp,hwp,hvq,hwq,hp,hq⟩ := concrete_probe row w hw r j v b he
    have ep := hmatch _ _ _ hrp hwp
    have eq := hmatch _ _ _ hvq hwq
    rw [(hz r).2.2 p, hp, ht] at ep
    rw [hy, ht, hq] at eq
    have np : (wireBase (S := ℤ) row (r,j) p : ℚ) ≠ 0 := by
      exact Int.cast_ne_zero.mpr (fun h0 => hwp (by simp [hComp,h0]))
    have nq : (varBase (S := ℤ) v q : ℚ) ≠ 0 := by
      exact Int.cast_ne_zero.mpr (fun h0 => hvq (by simp [fComp,h0]))
    have et := (mul_right_cancel₀ nq eq).symm
    have ez := (mul_right_cancel₀ np ep).trans et
    refine ⟨?_,et⟩
    cases b <;> simp at ez ⊢
    · exact neg_eq_iff_eq_neg.mp ez
    · exact ez
  have ze (r : Fin R) (j : Fin 4) : z r j = rowEval (row r) y j := by
    cases he : row r j with
    | none =>
      rw [(hz r).1 j (by simp [rowEval,he])]
      simp [rowEval,he]
    | some p =>
      obtain ⟨v,b⟩ := p
      simpa only [rowEval,he] using (active r j v b he).1
  have hl : RowLaws row y := by
    intro r
    simp only [← ze]
    exact (hz r).2.1
  refine ⟨y,hl,?_,?_⟩
  · funext k x
    cases k with
    | inl r =>
      rw [(hz r).2.2 x, funext (ze r)]
      rfl
    | inr v =>
      rw [hy]
      simp only [fComp,varBase,tensor,coreQ,varAddr,Int.cast_mul,box_cast]
  · funext e x
    obtain ⟨r,j⟩ := e
    cases he : row r j with
    | none =>
      rw [hhs _ x (by simp [hComp,occValue,he])]
      simp [hComp,occValue,he]
    | some p =>
      obtain ⟨v,b⟩ := p
      rw [ht, (active r j v b he).2]
      simp [hComp,occValue,wireBase,he,wireBaseAt,tensor,coreP,wireAddr,box_cast]

#print axioms iso_matched
end Q4
