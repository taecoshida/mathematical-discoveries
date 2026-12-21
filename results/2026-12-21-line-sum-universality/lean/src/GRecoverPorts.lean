import GAssemblyLaws
namespace GQ.Tile
variable {q R V : ℕ} (T : Tile q) (row : Fin R → Fin q → Option (Fin V × Bool)) (w : Fin V → ℤ)

theorem pack_recover_ports
    (z : Fin (aVars q R V) → Cell q → ℚ) (hl : ∀ v, Lines (z v))
    (hr : ∀ x, Q4.RowLaws (assembleRow row (T.sign row)) (fun v => z v x))
    (hs : ∀ v, Q4.Supported (T.pack row w v) (z v)) :
    let y := fun v => z (aB q R v) T.base
    RowLaws row y ∧
    (∀ r j, z (aA q V r) (T.p j) = T.s j * rowEval (row r) y j) ∧
    (∀ v x, z (aB q R v) x = y v * T.B x) ∧
    (∀ e : Occ q R, ∀ x, z (aC V e) x =
      T.s e.2 * rowEval (row e.1) y e.2 * T.C e.2 x) := by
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
  refine ⟨hy, hpa, hb, ?_⟩
  intro e x
  rw [hc e,hpc e]
end GQ.Tile
