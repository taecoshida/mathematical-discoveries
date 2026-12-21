import GAssembly
import Mathlib.Algebra.Order.Ring.Abs
namespace GQ.Tile
variable {q R V : ℕ} (T : Tile q) (row : Fin R → Fin q → Option (Fin V × Bool)) (w : Fin V → ℤ)

theorem pm {x : ℤ} (h : |x| = 1) : x = 1 ∨ x = -1 := by
  rcases le_total 0 x with a|a
  · rw [abs_of_nonneg a] at h; exact Or.inl h
  · rw [abs_of_nonpos a] at h; omega
theorem sq_one {x : ℤ} (h : |x| = 1) : x * x = 1 := by
  rcases pm h with rfl|rfl <;> norm_num
theorem qsq_one {x : ℤ} (h : |x| = 1) : (x : ℚ) * x = 1 := by exact_mod_cast sq_one h

theorem pack_law_iff {S : Type} [CommRing S] (y : Fin (aVars q R V) → S) :
    Q4.RowLaws (assembleRow row (T.sign row)) y ↔ ∀ e : Occ q R,
      y (aD V e) = y (aA q V e.1) - y (aC V e) ∧
      y (aE V e) = (T.s e.2 : S) * (T.u e.2 : S) *
        rowEval (row e.1) (fun v => y (aB q R v)) e.2 - y (aC V e) := by
  rw [aLaws]
  apply forall_congr'
  intro e
  have h := pm (show |T.s e.2 * T.u e.2| = 1 by rw [abs_mul,T.sv,T.uv,one_mul])
  rw [← Int.cast_mul]
  cases hr : row e.1 e.2 with
  | none => simp [rowEval,hr]
  | some p =>
    obtain ⟨v,b⟩ := p
    cases b <;> rcases h with h|h <;> simp [rowEval,sign,hr,h]

theorem pack_laws (x : Cell q) :
    Q4.RowLaws (assembleRow row (T.sign row)) (fun v => T.pack row w v x) := by
  rw [T.pack_law_iff]
  intro e
  simp only [pack,aPack_A,aPack_B,aPack_C,aPack_D,aPack_E,sb,vb]
  cases hr : row e.1 e.2 with
  | none => simp [rowEval,hr]
  | some p =>
    obtain ⟨v,b⟩ := p
    cases b <;> simp [rowEval,hr,mul_assoc]

theorem pack_p (e : Occ q R) : T.pack row w (aD V e) (T.p e.2) = 0 := by
  simp [pack,ra,wc,T.atA,T.atC]

theorem pack_t (e : Occ q R) : T.pack row w (aE V e) (T.t e.2) = 0 := by
  simp only [pack,aPack_E,sb,wc,T.atB]
  rw [show T.s e.2 * T.u e.2 * rowEval (row e.1) w e.2 * (T.u e.2 * T.C e.2 (T.t e.2)) =
    T.s e.2 * rowEval (row e.1) w e.2 * T.C e.2 (T.t e.2) * (T.u e.2 * T.u e.2) by ring,
    sq_one (T.uv _),mul_one,sub_self]

theorem eval_mul {z : Fin V → ℚ} (k : ℚ) (hz : ∀ v, z v = k * (w v : ℚ)) (e : Occ q R) :
    rowEval (row e.1) z e.2 = k * ((rowEval (row e.1) w e.2 : ℤ) : ℚ) := by
  cases hr : row e.1 e.2 with
  | none => simp [rowEval,hr]
  | some p =>
    obtain ⟨v,b⟩ := p
    cases b <;> simp [rowEval,hr,hz]

theorem eval_right (z : Fin V → ℚ) (k : ℚ) (e : Occ q R) :
    rowEval (row e.1) (fun v => z v * k) e.2 = rowEval (row e.1) z e.2 * k := by
  cases hr : row e.1 e.2 with
  | none => simp [rowEval,hr]
  | some p =>
    obtain ⟨v,b⟩ := p
    cases b <;> simp [rowEval,hr]
end GQ.Tile
