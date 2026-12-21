import GAssemblyLaws
namespace GQ.Tile
variable {q R V : ℕ} (T : Tile q) (row : Fin R → Fin q → Option (Fin V × Bool)) (w : Fin V → ℤ)

theorem pack_unique
    (hk : ∀ z : Fin V → ℚ, RowLaws row z → ∃ k : ℚ, ∀ v, z v = k * (w v : ℚ))
    (z : Fin (aVars q R V) → Cell q → ℚ) (hl : ∀ v, Lines (z v))
    (hr : ∀ x, Q4.RowLaws (assembleRow row (T.sign row)) (fun v => z v x))
    (hs : ∀ v, Q4.Supported (T.pack row w v) (z v)) :
    ∃ k : ℚ, ∀ v x, z v x = k * T.pack row w v x := by
  let y := fun v => z (aB q R v) T.base
  have ha (r : Fin R) := T.aspan (rowEval (row r) w) _ (hl (aA q V r))
    (by simpa only [pack,aPack_A,ra] using hs (aA q V r))
  have hb (v : Fin V) (x : Cell q) : z (aB q R v) x = y v * T.B x :=
    T.bspan _ (hl (aB q R v)) (fun x hx => hs _ x (by simp [pack,vb,hx])) x
  have hc (e : Occ q R) := T.cspan e.2 _ (hl (aC V e))
    (fun x hx => hs _ x (by simp [pack,wc,hx]))
  have law (x : Cell q) := (T.pack_law_iff row _).mp (hr x)
  have hpc (e : Occ q R) :
      z (aC V e) (T.p e.2) = T.s e.2 * rowEval (row e.1) y e.2 := by
    have ht := hs _ _ (T.pack_t row w e)
    rw [(law _ e).2, sub_eq_zero] at ht
    have he (x : Cell q) : (fun v => z (aB q R v) x) = (fun v => y v * T.B x) :=
      funext fun v => hb v x
    rw [he,eval_right row y _ e,T.atB,Int.cast_mul,hc e] at ht
    apply mul_right_cancel₀ (show (T.C e.2 (T.t e.2) : ℚ) ≠ 0 by
      intro hh
      have hz := qsq_one (T.ct e.2)
      rw [hh,zero_mul] at hz
      exact zero_ne_one hz)
    rw [← ht]
    calc
      _ = T.s e.2 * rowEval (row e.1) y e.2 * T.C e.2 (T.t e.2) *
          ((T.u e.2 : ℚ) * T.u e.2) := by ring
      _ = _ := by rw [qsq_one (T.uv _),mul_one]
  have hpa (r : Fin R) (j : Fin q) :
      z (aA q V r) (T.p j) = T.s j * rowEval (row r) y j := by
    have ht := hs _ _ (T.pack_p row w (r,j))
    rw [(law _ (r,j)).1,sub_eq_zero] at ht
    exact ht.trans (hpc (r,j))
  have hy : RowLaws row y := by
    intro r
    convert (ha r).1 using 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hpa,← mul_assoc,qsq_one (T.sv _),one_mul]
  obtain ⟨k,hk⟩ := hk y hy
  have ua (r : Fin R) (x : Cell q) : z (aA q V r) x = k * T.ra row w r x := by
    apply (ha r).2 k _ x
    intro j
    rw [hpa, T.atA, Int.cast_mul, show rowEval (row r) y j =
      k * ((rowEval (row r) w j : ℤ) : ℚ) from eval_mul row w k hk (r,j)]
    ring
  have ub (v : Fin V) (x : Cell q) : z (aB q R v) x = k * T.vb w v x := by
    rw [hb,hk,vb,Int.cast_mul]; ring
  have uc (e : Occ q R) (x : Cell q) : z (aC V e) x = k * T.wc row w e x := by
    rw [hc e,hpc,eval_mul row w k hk e,wc,Int.cast_mul,Int.cast_mul]; ring
  refine ⟨k, aCases (q := q) (R := R) (V := V) ?_ ?_ ?_ ?_ ?_⟩
  · simpa only [pack,aPack_A] using ua
  · simpa only [pack,aPack_B] using ub
  · simpa only [pack,aPack_C] using uc
  · intro e x
    rw [(law x e).1,ua,uc,pack,aPack_D,Int.cast_sub,mul_sub]
  · intro e x
    have he : (fun v => z (aB q R v) x) = (fun v => y v * T.B x) :=
      funext fun v => hb v x
    rw [(law x e).2,he,eval_right row y _ e,eval_mul row w k hk e,uc,pack,aPack_E]
    simp only [sb,Int.cast_sub,Int.cast_mul]
    ring
#print axioms pack_unique
end GQ.Tile
