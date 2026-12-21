import QMatch
import QCoreAux

namespace Q4
structure GlueData (I : Type*) {A V : Type*}
    (row : A → Fin 4 → Option (V × Bool)) (w : V → ℤ) where
  rowI : A → Grid I → ℤ
  rowQ : A → (Fin 4 → ℚ) → Grid I → ℚ
  varB : V → Grid I → ℤ
  wireB : (A × Fin 4) → Grid I → ℤ

namespace GlueData
variable {I A V : Type*} {row : A → Fin 4 → Option (V × Bool)} {w : V → ℤ}
    (d : GlueData I row w)

def Fcomp : Sum A V → Grid I → ℤ
  | .inl r => d.rowI r
  | .inr v => fun x => w v * d.varB v x

def Hcomp (e : A × Fin 4) (x : Grid I) : ℤ :=
  (match row e.1 e.2 with | none => 0 | some (v,_) => w v) * d.wireB e x

variable [DecidableEq I]
structure Valid : Prop where
  hFl : ∀ k, Lines (d.Fcomp k)
  hHl : ∀ e, Lines (d.Hcomp e)
  hF : ∀ k l, k ≠ l → LineSeparated (d.Fcomp k) (d.Fcomp l)
  hH : ∀ k l, k ≠ l → LineSeparated (d.Hcomp k) (d.Hcomp l)
  href : ∀ k e x, d.Fcomp k x ≠ 0 → d.Hcomp e x ≠ 0 → d.Fcomp k x = d.Hcomp e x
  hvalsF : ∀ k x, d.Fcomp k x = 0 ∨ ∃ v, |d.Fcomp k x| = |w v|
  hvalsH : ∀ e x, d.Hcomp e x = 0 ∨ ∃ v, |d.Hcomp e x| = |w v|
  hattain : ∀ v, ∃ k x, |d.Fcomp k x| = |w v|
  hrow : ∀ r (g : Grid I → ℚ), Lines g → Supported (d.rowI r) g →
    ∃ z : Fin 4 → ℚ, Supported (rowEval (row r) w) z ∧
      z 0 + z 1 + z 2 + z 3 = 0 ∧ ∀ x, g x = d.rowQ r z x
  hvar : ∀ v (g : Grid I → ℚ), Lines g → Supported (d.varB v) g →
    ∃ y : ℚ, ∀ x, g x = y * (d.varB v x : ℚ)
  hwire : ∀ e (g : Grid I → ℚ), Lines g → Supported (d.wireB e) g →
    ∃ t : ℚ, ∀ x, g x = t * (d.wireB e x : ℚ)
  hscale : ∀ r (k : ℚ) x,
    d.rowQ r (fun j => k * ((rowEval (row r) w j : ℤ) : ℚ)) x = k * (d.rowI r x : ℚ)
  hprobe : ∀ r j v b, row r j = some (v,b) → ∃ p q,
    d.Fcomp (.inl r) p ≠ 0 ∧ d.Hcomp (r,j) p ≠ 0 ∧
    d.Fcomp (.inr v) q ≠ 0 ∧ d.Hcomp (r,j) q ≠ 0 ∧
    (∀ z, d.rowQ r z p = (if b then 1 else -1 : ℚ) * z j * (d.wireB (r,j) p : ℚ)) ∧
    (d.wireB (r,j) q : ℚ) = (d.varB v q : ℚ)

variable [Fintype A] [Fintype V]
def W : Grid (Option I) → ℤ :=
  layer (fun x => ∑ k, d.Fcomp k x) (fun x => ∑ e, d.Hcomp e x)

omit [Fintype A] [Fintype V] in
theorem matched (hd : d.Valid)
    (hk : ∀ y : V → ℚ, RowLaws row y → ∃ k : ℚ, ∀ v, y v = k * (w v : ℚ))
    (f : Sum A V → Grid I → ℚ) (h : A × Fin 4 → Grid I → ℚ)
    (hfl : ∀ k, Lines (f k)) (hhl : ∀ e, Lines (h e))
    (hfs : ∀ k, Supported (d.Fcomp k) (f k))
    (hhs : ∀ e, Supported (d.Hcomp e) (h e))
    (hmatch : ∀ k e x, d.Fcomp k x ≠ 0 → d.Hcomp e x ≠ 0 → f k x = h e x) :
    ∃ c : ℚ, (∀ k x, f k x = c * (d.Fcomp k x : ℚ)) ∧
      (∀ e x, h e x = c * (d.Hcomp e x : ℚ)) := by
  classical
  choose z hz using fun r => hd.hrow r _ (hfl (.inl r)) (hfs (.inl r))
  choose y hy using fun v => hd.hvar v _ (hfl (.inr v))
    (fun x hx => hfs (.inr v) x (by simp [Fcomp,hx]))
  choose t ht using fun e => hd.hwire e _ (hhl e)
    (fun x hx => hhs e x (by simp [Hcomp,hx]))
  have active (r : A) (j : Fin 4) (v : V) (b : Bool) (he : row r j = some (v,b)) :
      z r j = (if b then y v else -y v) ∧ t (r,j) = y v := by
    obtain ⟨p,q,hrp,hwp,hvq,hwq,hp,hq⟩ := hd.hprobe r j v b he
    have ep := hmatch _ _ _ hrp hwp
    have eq := hmatch _ _ _ hvq hwq
    rw [(hz r).2.2 p, hp, ht] at ep
    rw [hy, ht, hq] at eq
    have np : (d.wireB (r,j) p : ℚ) ≠ 0 := by
      exact Int.cast_ne_zero.mpr (fun h0 => hwp (by simp [Hcomp,h0]))
    have nq : (d.varB v q : ℚ) ≠ 0 := by
      exact Int.cast_ne_zero.mpr (fun h0 => hvq (by simp [Fcomp,h0]))
    have et := (mul_right_cancel₀ nq eq).symm
    have ez := (mul_right_cancel₀ np ep).trans et
    refine ⟨?_,et⟩
    cases b <;> simp at ez ⊢
    · exact neg_eq_iff_eq_neg.mp ez
    · exact ez
  have ze (r : A) (j : Fin 4) : z r j = rowEval (row r) y j := by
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
  obtain ⟨c,hc⟩ := hk y hl
  have zc (r : A) : z r = fun j => c * ((rowEval (row r) w j : ℤ) : ℚ) := by
    funext j
    rw [ze]
    cases he : row r j with
    | none => simp [rowEval,he]
    | some p =>
      obtain ⟨v,b⟩ := p
      cases b <;> simp [rowEval,he,hc]
  refine ⟨c, ?_, ?_⟩
  · intro k x
    cases k with
    | inl r =>
      rw [(hz r).2.2 x, zc]
      exact hd.hscale r c x
    | inr v => simp only [hy, hc, Fcomp, Int.cast_mul, mul_assoc]
  · rintro ⟨r,j⟩ x
    cases he : row r j with
    | none =>
      have h0 : d.Hcomp (r,j) x = 0 := by simp [Hcomp,he]
      simp [hhs _ x h0,h0]
    | some p =>
      obtain ⟨v,b⟩ := p
      rw [ht, (active r j v b he).2, hc]
      simp [Hcomp,he,mul_assoc]

variable [Nonempty I]
theorem assemble (hd : d.Valid) (hw : ∀ v, w v ≠ 0) (hp : Primitive w)
    (hk : ∀ y : V → ℚ, RowLaws row y → ∃ k : ℚ, ∀ v, y v = k * (w v : ℚ)) :
    Lines d.W ∧ Circuit (fun x => (d.W x : ℚ)) ∧ Primitive d.W ∧ Magnitudes d.W w := by
  classical
  have hv : ∃ v, w v ≠ 0 := by
    by_contra! h
    have hu := hp 0 (fun v => by simp [h v])
    simp at hu
  obtain ⟨v,hv⟩ := hv
  obtain ⟨k,x,hx⟩ := hd.hattain v
  have hn : d.Fcomp k x ≠ 0 := by
    intro h
    rw [h, abs_zero, eq_comm, abs_eq_zero] at hx
    exact hv hx
  have hm : Magnitudes d.W w :=
    layer_magnitudes (separated_sum_magnitudes hd.hF hd.hvalsF hw hd.hattain)
      (separated_sum_values hd.hH hd.hvalsH) (separated_sum_overlap hd.hF hd.hH hd.href)
  refine ⟨layer_lines _ _ (separated_sum_lines _ hd.hFl) (separated_sum_lines _ hd.hHl),
    ?_, primitive_of_magnitudes hm hp, hm⟩
  unfold W
  rw [rat_layer, cast_sum_fun d.Fcomp, cast_sum_fun d.Hcomp]
  apply separated_layer_circuit
    (F := fun k x => (d.Fcomp k x : ℚ)) (H := fun e x => (d.Hcomp e x : ℚ))
    (fun i => lines_cast (hd.hFl i)) (fun e => lines_cast (hd.hHl e))
    (fun i j hij => lineSeparated_cast (hd.hF i j hij))
    (fun i j hij => lineSeparated_cast (hd.hH i j hij))
    ⟨k,x,Int.cast_ne_zero.mpr hn⟩
  · intro i e a hi he
    exact congrArg (Int.cast : ℤ → ℚ)
      (hd.href i e a (Int.cast_ne_zero.mp hi) (Int.cast_ne_zero.mp he))
  · intro f h hfl hhl hfs hhs hmatch
    exact d.matched hd hk f h hfl hhl
      (fun i x h0 => hfs i x (Int.cast_eq_zero.mpr h0))
      (fun i x h0 => hhs i x (Int.cast_eq_zero.mpr h0))
      (fun i e x hi he => hmatch i e x (Int.cast_ne_zero.mpr hi) (Int.cast_ne_zero.mpr he))

#print axioms matched
#print axioms assemble
end GlueData
end Q4
