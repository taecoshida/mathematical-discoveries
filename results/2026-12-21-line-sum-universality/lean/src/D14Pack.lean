import D14Tile
namespace GQ.RingTile
open GQ.Tile GQ.FullTile
variable {q R V : ℕ} (T : RingTile q) (row : Fin R → Fin q → Option (Fin V × Bool))
  {S : Type} [CommRing S]

theorem sign_sq {x : ℤ} (h : |x| = 1) : (x : S) * x = 1 := by
  rw [← Int.cast_mul, Tile.sq_one h, Int.cast_one]

theorem cancel_sign {x : ℤ} (h : |x| = 1) {a b : S} (e : a * x = b * x) : a = b := by
  simpa only [mul_assoc,sign_sq h,mul_one] using congrArg (fun t : S => t * x) e

theorem eval_right_ring (z : Fin V → S) (k : S) (e : Occ q R) :
    rowEval (row e.1) (fun v => z v * k) e.2 = rowEval (row e.1) z e.2 * k := by
  cases hr : row e.1 e.2 with
  | none => simp [rowEval,hr]
  | some p =>
    obtain ⟨v,b⟩ := p
    cases b <;> simp [rowEval,hr]

theorem pack_inverse_ring
    (z : Fin (aVars q R V) → Cell q → S) (hl : ∀ v, Lines (z v))
    (hr : ∀ x, Q4.RowLaws (assembleRow row (T.toTile.sign row)) (fun v => z v x))
    (hs : ∀ v, Q4.Supported (T.toTile.pack row (fun _ => 1) v) (z v)) :
    RowLaws row (fun v => z (aB q R v) T.base) ∧
    z = T.packG row (fun v => z (aB q R v) T.base) := by
  let y := fun v => z (aB q R v) T.base
  have hb (v : Fin V) (x : Cell q) : z (aB q R v) x = y v * T.B x :=
    T.recoverB S _ (hl (aB q R v)) (fun x hx => hs _ x (by simp [pack,vb,hx])) x
  have hc (e : Occ q R) := T.recoverC S e.2 _ (hl (aC V e))
    (fun x hx => hs _ x (by simp [pack,wc,hx]))
  have law (x : Cell q) := (T.toTile.pack_law_iff row _).mp (hr x)
  have hpc (e : Occ q R) :
      z (aC V e) (T.p e.2) = T.s e.2 * rowEval (row e.1) y e.2 := by
    have ht := hs _ _ (T.toTile.pack_t row (fun _ => 1) e)
    rw [(law _ e).2, sub_eq_zero] at ht
    have he (x : Cell q) : (fun v => z (aB q R v) x) = (fun v => y v * T.B x) :=
      funext fun v => hb v x
    rw [he,eval_right_ring row y _ e,T.atB,Int.cast_mul,hc e] at ht
    apply cancel_sign (T.ct e.2)
    rw [← ht]
    calc
      _ = T.s e.2 * rowEval (row e.1) y e.2 * T.C e.2 (T.t e.2) *
          ((T.u e.2 : S) * T.u e.2) := by ring
      _ = _ := by rw [sign_sq (T.uv _),mul_one]
  have hpa (r : Fin R) (j : Fin q) :
      z (aA q V r) (T.p j) = T.s j * rowEval (row r) y j := by
    have ht := hs _ _ (T.toTile.pack_p row (fun _ => 1) (r,j))
    rw [(law _ (r,j)).1,sub_eq_zero] at ht
    exact ht.trans (hpc (r,j))
  have hrow (r : Fin R) : (∑ j, rowEval (row r) y j = 0) ∧
      z (aA q V r) = T.raG row y r := by
    obtain ⟨u,hu,he⟩ := T.recoverA S (rowEval (row r) (fun _ => 1)) _ (hl (aA q V r))
      (by simpa only [Tile.pack,aPack_A,Tile.ra] using hs (aA q V r))
    have eu : u = rowEval (row r) y := by
      funext j
      apply cancel_sign (T.sv j)
      rw [mul_comm,← T.agen_port,← he,hpa,mul_comm]
    subst u
    exact ⟨hu,he⟩
  have hy : RowLaws row y := fun r => (hrow r).1
  have ha (r : Fin R) := (hrow r).2
  have hcf (e : Occ q R) (x : Cell q) : z (aC V e) x =
      T.s e.2 * rowEval (row e.1) y e.2 * T.C e.2 x := by
    rw [hc e,hpc e]
  refine ⟨hy, funext (aCases (q := q) (R := R) (V := V) ?_ ?_ ?_ ?_ ?_)⟩
  · simpa only [packG,aPack_A] using ha
  · intro v
    rw [packG,aPack_B]
    exact funext (hb v)
  · intro e
    rw [packG,aPack_C]
    exact funext (hcf e)
  · intro e
    funext x
    rw [(law x e).1,ha,hcf,packG,aPack_D]
    rfl
  · intro e
    funext x
    have he : (fun v => z (aB q R v) x) = (fun v => y v * T.B x) :=
      funext fun v => hb v x
    rw [(law x e).2,he,eval_right_ring row y _ e,hcf,packG,aPack_E,← mul_assoc]
    rfl

end GQ.RingTile
