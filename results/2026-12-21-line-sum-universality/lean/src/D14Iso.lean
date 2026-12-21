import D14IsoSpans
import D14IsoGlue
namespace Q4
variable {R V : ℕ} {S : Type} [CommRing S]
theorem rowProbe_ring_identity (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool) (z : Fin 4 → S) :
    rowTensor r z (rPoint r v j) =
      (if b then 1 else -1 : S) * z j * ((wireBaseAt r v j b (rPoint r v j) : ℤ) : S) := by
  rw [rowTensor_rPoint,wireBaseAt_rPoint]
  have hc : (rowAddr r (rmeet r v j) : S) = ((rowAddr r (rmeet r v j) : ℤ) : S) :=
    (Iso.cast_box _ _ _ S).symm
  rw [hc]
  unfold wireSign
  push_cast
  cases b <;> simp [sigma]

theorem concrete_probe_ring (row : RowMap R V) (w : Fin V → ℤ) (hw : ∀ v, w v ≠ 0)
    (r : Fin R) (j : Fin 4) (v : Fin V) (b : Bool) (he : row r j = some (v,b)) :
    ∃ p q,
      fComp row w (.inl r) p ≠ 0 ∧ hComp row w (r,j) p ≠ 0 ∧
      fComp row w (.inr v) q ≠ 0 ∧ hComp row w (r,j) q ≠ 0 ∧
      (∀ z : Fin 4 → S, rowTensor r z p =
        (if b then 1 else -1 : S) * z j * ((wireBase row (r,j) p : ℤ) : S)) ∧
      ((wireBase row (r,j) q : ℤ) : S) = ((varBase v q : ℤ) : S) := by
  refine ⟨rPoint r v j, vPoint r v j b, ?_,?_,?_,?_,?_,?_⟩
  · change rowTensor r (rowEval (row r) w) (rPoint r v j) ≠ 0
    apply rowTensor_rPoint_nonzero
    rw [rowEval,he]
    cases b <;> simp [hw]
  · change occValue row w (r,j) * wireBase row (r,j) (rPoint r v j) ≠ 0
    simp only [occValue,wireBase,he,wireBaseAt_rPoint]
    exact mul_ne_zero (hw _) (wireSign_ne _ _ _ _)
  · exact mul_ne_zero (hw _) (varBase_vPoint_nonzero _ _ _ _)
  · change occValue row w (r,j) * wireBase row (r,j) (vPoint r v j b) ≠ 0
    simp only [occValue,wireBase,he,wireBaseAt_vPoint]
    exact mul_ne_zero (hw _) (varBase_vPoint_nonzero _ _ _ _)
  · intro z
    simpa only [wireBase,he] using rowProbe_ring_identity r v j b z
  · simp only [wireBase,he,wireBaseAt_vPoint]

section
variable {row : RowMap R V} {w : Fin V → ℤ}
theorem iso_matched_ring (hw : ∀ v, w v ≠ 0)
    (f : Fin R ⊕ Fin V → Grid (CAxes R V) → S)
    (h : Fin R × Fin 4 → Grid (CAxes R V) → S)
    (hfl : ∀ k, Lines (f k)) (hhl : ∀ e, Lines (h e))
    (hfs : ∀ k, Supported (fComp row w k) (f k))
    (hhs : ∀ e, Supported (hComp row w e) (h e))
    (hmatch : ∀ k e x, fComp row w k x ≠ 0 → hComp row w e x ≠ 0 → f k x = h e x) :
    ∃ y : Fin V → S, RowLaws row y ∧ f = fComp row y ∧ h = hComp row y := by
  classical
  choose z hz using fun r => rowTensor_span_ring r (rowEval (row r) w) _ (hfl (.inl r)) (hfs (.inl r))
  choose y hy using fun v => concrete_var_span_ring row w v _ (hfl (.inr v))
    (fun x hx => hfs (.inr v) x (mul_eq_zero_of_right _ hx))
  choose t ht using fun e => concrete_wire_span_ring row w e _ (hhl e)
    (fun x hx => hhs e x (mul_eq_zero_of_right _ hx))
  simp only [concreteData] at hy ht
  have active (r : Fin R) (j : Fin 4) (v : Fin V) (b : Bool) (he : row r j = some (v,b)) :
      z r j = (if b then y v else -y v) ∧ t (r,j) = y v := by
    obtain ⟨p,q,hrp,hwp,hvq,hwq,hp,hq⟩ := concrete_probe_ring (S := S) row w hw r j v b he
    have ep := hmatch _ _ _ hrp hwp
    have eq := hmatch _ _ _ hvq hwq
    rw [(hz r).2.2 p, hp, ht] at ep
    rw [hy, ht, hq] at eq
    have np : |(wireBase (S := ℤ) row (r,j) p)| = 1 := by
      have hn : wireBase (S:=ℤ) row (r,j) p ≠ 0 := fun h0 => hwp (by simp [hComp,h0])
      simpa only [wireBase,he] using (wireBaseAt_abs r v j b p).resolve_left (by simpa only [wireBase,he] using hn)
    have nq : |(varBase (S := ℤ) v q)| = 1 :=
      (varBase_abs v q).resolve_left (fun h0 => hvq (by simp [fComp,h0]))
    have et := (sign_cancel_ring _ nq eq).symm
    have ez := (sign_cancel_ring _ np ep).trans et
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
      simp only [fComp,varBase,tensor,coreQ,varAddr,Int.cast_mul]
      rw [Iso.cast_box _ _ _ S, Iso.cast_box _ _ _ S]
  · funext e x
    obtain ⟨r,j⟩ := e
    cases he : row r j with
    | none =>
      rw [hhs _ x (by simp [hComp,occValue,he])]
      simp [hComp,occValue,he]
    | some p =>
      obtain ⟨v,b⟩ := p
      rw [ht, (active r j v b he).2]
      simp only [hComp,occValue,wireBase,he,wireBaseAt,tensor,coreP,wireAddr,Int.cast_mul]
      rw [Iso.cast_box _ _ _ S, Iso.cast_box _ _ _ S]
      simp

end
theorem iso_inverse_ring (row : RowMap R V) (g : Grid (Option (CAxes R V)) → S)
    (hg : Lines g) (hs : Supported (isoMask row) g) :
    ∃ y : Fin V → S, RowLaws row y ∧ g = isoW row y := by
  let w : Fin V → ℤ := fun _ => 1
  let F := fComp row w
  let H := hComp row w
  have hf : ∀ k l, k ≠ l → LineSeparated (F k) (F l) := concrete_fsep
  have hh : ∀ k l, k ≠ l → LineSeparated (H k) (H l) := concrete_hsep
  have hm : isoMask row = layer (fun x => ∑ k, F k x) (fun x => ∑ e, H e x) := by
    simp only [isoMask, GlueData.W, cdata_Fcomp, cdata_Hcomp]
    rfl
  rw [hm] at hs
  obtain ⟨a,b,ha,hb,hsa,hsb,he,eg⟩ := layer_decompose_ring hg hs
  obtain ⟨y,hy,ey,ey'⟩ := iso_matched_ring (row := row) (w := w) (fun _ => one_ne_zero)
    (splitPartRing F a) (splitPartRing H b)
    (split_lines_ring F a hf ha hsa) (split_lines_ring H b hh hb hsb)
    (split_supported_ring F a) (split_supported_ring H b)
    (split_match_ring hf hh (fun x hx hx' => he x
      (separated_sum_overlap hf hh concrete_overlap x hx hx')))
  refine ⟨y,hy,?_⟩
  rw [eg,isoW,← ey,← ey']
  exact congrArg₂ layer (funext (split_sum_ring F a hf hsa)).symm (funext (split_sum_ring H b hh hsb)).symm

#print axioms iso_matched_ring
#print axioms iso_inverse_ring
end Q4
