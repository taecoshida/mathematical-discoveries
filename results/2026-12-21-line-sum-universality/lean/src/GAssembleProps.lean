import GAssembly
import Mathlib.Algebra.Order.Ring.Abs
namespace GQ.Tile
variable {q R V : ℕ} (T : Tile q) (row : Fin R → Fin q → Option (Fin V × Bool)) (w : Fin V → ℤ)

private theorem scaled {f : Cell q → ℤ} (c : ℤ) (h : Lines f) :
    Lines (fun x => c * f x) := by
  intro i x
  rw [← Finset.mul_sum, h i x, mul_zero]

private theorem diff {f g : Cell q → ℤ} (h : Lines f) (k : Lines g) :
    Lines (fun x => f x - g x) := by
  intro i x
  rw [Finset.sum_sub_distrib, h i x, k i x, sub_self]

theorem pack_lines (hl : RowLaws row w) : ∀ v, Lines (T.pack row w v) := by
  have ha (r) : Lines (T.ra row w r) := T.al _ (hl r)
  have hb (v) : Lines (T.vb w v) := scaled _ T.bl
  have hc (e) : Lines (T.wc row w e) := scaled _ (T.cl _)
  have hs (e) : Lines (T.sb row w e) := scaled _ T.bl
  apply aCases <;> intro i <;> simp only [pack,aPack_A,aPack_B,aPack_C,aPack_D,aPack_E]
  · exact ha i
  · exact hb i
  · exact hc i
  · exact diff (ha _) (hc _)
  · exact diff (hs _) (hc _)

theorem pack_prim (hp : Q4.Primitive w) :
    ∀ d : ℤ, (∀ v x, d ∣ T.pack row w v x) → IsUnit d := by
  intro d h
  apply hp d
  intro v
  simpa only [pack,aPack_B,vb,T.bb,mul_one] using h (aB q R v) T.base

private def Good (z : ℤ) := z = 0 ∨ ∃ v, |z| = |w v|

private theorem good_eval (r : Fin R) (j : Fin q) : Good w (rowEval (row r) w j) := by
  cases h : row r j with
  | none => exact .inl (by simp [rowEval,h])
  | some p =>
    obtain ⟨v,b⟩ := p
    exact .inr ⟨v, by cases b <;> simp [rowEval,h]⟩

private theorem good_abs {z t : ℤ} (h : |z| = |t|) (ht : Good w t) : Good w z := by
  rcases ht with rfl|⟨v,hv⟩
  · exact .inl (abs_eq_zero.mp (h.trans abs_zero))
  · exact .inr ⟨v,h.trans hv⟩

private theorem good_diff {x y : ℤ} (hx : Good w x) (hy : Good w y)
    (he : x ≠ 0 → y ≠ 0 → x = y) : Good w (x-y) := by
  by_cases hx' : x = 0
  · exact good_abs w (by rw [hx',zero_sub,abs_neg]) hy
  by_cases hy' : y = 0
  · rwa [hy',sub_zero]
  · exact .inl (sub_eq_zero.mpr (he hx' hy'))

theorem pack_mags :
    Q4.Magnitudes (fun a : Fin (aVars q R V) × Cell q => T.pack row w a.1 a.2) w := by
  constructor
  · rintro ⟨i,x⟩
    change Good w (T.pack row w i x)
    have ha (r) : Good w (T.ra row w r x) := by
      rcases T.av (rowEval (row r) w) x with h|⟨j,h⟩
      · exact .inl h
      · exact good_abs w h (good_eval row w r j)
    have hb (v) : Good w (T.vb w v x) := by
      rcases T.bv x with h|h
      · exact .inl (by simp [vb,h])
      · exact .inr ⟨v, by simp [vb,abs_mul,h]⟩
    have hc (e) : Good w (T.wc row w e x) := by
      rcases T.cv e.2 x with h|h
      · exact .inl (by simp [wc,h])
      · exact good_abs w (by simp [wc,abs_mul,h,T.sv]) (good_eval row w e.1 e.2)
    have hs (e) : Good w (T.sb row w e x) := by
      rcases T.bv x with h|h
      · exact .inl (by simp [sb,h])
      · exact good_abs w (by simp [sb,abs_mul,h,T.sv,T.uv]) (good_eval row w e.1 e.2)
    induction i using aCases <;> simp only [pack,aPack_A,aPack_B,aPack_C,aPack_D,aPack_E]
    · exact ha _
    · exact hb _
    · exact hc _
    · rename_i e
      apply good_diff w (ha _) (hc _)
      intro h1 h2
      have ex := T.ac _ e.2 x h1 (fun h => h2 (by simp [wc,h]))
      simp only [ra,wc,ex,T.atA,T.atC,mul_one]
    · rename_i e
      apply good_diff w (hs _) (hc _)
      intro h1 h2
      have ex := T.bc e.2 x (fun h => h1 (by simp [sb,h])) (fun h => h2 (by simp [wc,h]))
      have eu : T.u e.2 * T.u e.2 = 1 := by
        have h := T.uv e.2
        rcases le_total 0 (T.u e.2) with h'|h'
        · rw [abs_of_nonneg h'] at h
          rw [h,one_mul]
        · rw [abs_of_nonpos h'] at h
          rw [neg_eq_iff_eq_neg.mp h]; norm_num
      simp only [sb,wc,ex,T.atB]
      calc
        _ = T.s e.2 * rowEval (row e.1) w e.2 * T.C e.2 (T.t e.2) * (T.u e.2 * T.u e.2) := by ring
        _ = _ := by rw [eu,mul_one]
  · intro v
    exact ⟨(aB q R v,T.base),by simp [pack,vb,T.bb]⟩
#print axioms pack_lines
#print axioms pack_prim
#print axioms pack_mags
end GQ.Tile
