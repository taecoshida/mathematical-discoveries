import GUniversalDef
import GPackG
import GPackGInverse
import GLiftInt
import GFullTileConcrete

namespace GQ
set_option synthInstance.maxSize 512
variable {q R V : ℕ} (hq : 4 ≤ q) (T : FullTile q) (row : Fin R → Fin q → Option (Fin V × Bool))

theorem u_slot (x : Grid q (Fin (UDim q R V))) :
    (∀ (S : Type) [CommRing S] (y : Fin V → S), uW hq T row y x = 0) ∨
      ∃ v, (∀ (S : Type) [CommRing S] (y : Fin V → S), uW hq T row y x = y v) ∨
        (∀ (S : Type) [CommRing S] (y : Fin V → S), uW hq T row y x = -y v) := by
  rcases liftW_coord hq (assembleRow row (T.toTile.sign row)) (x ∘ uAxes q R V) with e|⟨i,t,e|e⟩
  · left; intro S _ y; exact e S _
  · rcases T.packG_slot row i t with a|⟨v,a|a⟩
    · left; intro S _ y; exact (e S _).trans (a S y)
    · exact .inr ⟨v,.inl fun S _ y => (e S _).trans (a S y)⟩
    · exact .inr ⟨v,.inr fun S _ y => (e S _).trans (a S y)⟩
  · rcases T.packG_slot row i t with a|⟨v,a|a⟩
    · left; intro S _ y; simpa only [uW,a,neg_zero] using e S (T.packG row y)
    · exact .inr ⟨v,.inr fun S _ y => by simpa only [uW,a] using e S (T.packG row y)⟩
    · exact .inr ⟨v,.inl fun S _ y => by simpa only [uW,a,neg_neg] using e S (T.packG row y)⟩

theorem u_lines {S : Type} [CommRing S] (y : Fin V → S) (hy : RowLaws row y) :
    Lines (uW hq T row y) :=
  Rec.lines_reindex (uAxes q R V) (liftW_lines hq _ _ (T.packG_lines row y hy) (T.packG_laws row y))

theorem u_supported {S : Type} [CommRing S] (y : Fin V → S) :
    Q4.Supported (uMask hq T row) (uW hq T row y) := by
  intro x hx
  rcases u_slot hq T row x with e|⟨v,e|e⟩
  · exact e S y
  · have h := e ℤ (fun _ => 1)
    change uMask hq T row x = 1 at h
    omega
  · have h := e ℤ (fun _ => 1)
    change uMask hq T row x = -1 at h
    omega

theorem u_support_iff {S U : Type} [CommRing S] [CommRing U] (y : Fin V → S) (z : Fin V → U) :
    Q4.Supported (uW hq T row y) (uW hq T row z) ↔ Q4.Supported y z := by
  constructor
  · intro h v hv
    simpa only [u_probe] using h (uRead (R:=R) hq T v) (by rw [u_probe,hv])
  · intro h x hx
    rcases u_slot hq T row x with e|⟨v,e|e⟩
    · exact e U z
    · rw [e] at hx; rw [e,h v hx]
    · rw [e,neg_eq_zero] at hx; rw [e,h v hx,neg_zero]

theorem u_inverse_rat (g : Grid q (Fin (UDim q R V)) → ℚ)
    (hg : Lines g) (hs : Q4.Supported (uMask hq T row) g) :
    ∃ y : Fin V → ℚ, RowLaws row y ∧ g = uW hq T row y := by
  let e := uAxes q R V
  obtain ⟨z,hzl,hzr,hzs,he⟩ := liftW_inverse hq (assembleRow row (T.toTile.sign row))
    (T.packG row (fun _ => (1:ℤ))) (fun x => g (x ∘ e.symm))
    (Rec.lines_reindex e.symm hg) (fun x hx => hs _ (by
      simpa [uMask,uW,e,Function.comp_def] using hx))
  have hs' : ∀ v, Q4.Supported (T.toTile.pack row (fun _ => 1) v) (z v) := by
    simpa only [T.packG_int] using hzs
  obtain ⟨hy,hz⟩ := T.packG_inverse row z hzl hzr hs'
  refine ⟨_,hy,funext fun x => ?_⟩
  rw [hz] at he
  simpa [uW,e,Function.comp_def] using congrFun he (x ∘ e)

theorem u_cast (y : Fin V → ℤ) (x : Grid q (Fin (UDim q R V))) :
    ((uW hq T row y x : ℤ) : ℚ) = uW hq T row (fun v => (y v : ℚ)) x := by
  rcases u_slot hq T row x with e|⟨v,e|e⟩ <;> simp only [e,Int.cast_zero,Int.cast_neg]

theorem u_inverse_int (g : Grid q (Fin (UDim q R V)) → ℤ)
    (hg : Lines g) (hs : Q4.Supported (uMask hq T row) g) :
    ∃ y : Fin V → ℤ, RowLaws row y ∧ g = uW hq T row y := by
  obtain ⟨z,hz,he⟩ := u_inverse_rat hq T row (fun x => (g x : ℚ))
    (fun j x => by simpa using congrArg (fun b : ℤ => (b : ℚ)) (hg j x))
    (fun x hx => Int.cast_eq_zero.mpr (hs x hx))
  let y : Fin V → ℤ := fun v => g (uRead (R:=R) hq T v)
  have ey (v : Fin V) : (y v : ℚ) = z v := by
    simpa only [y,u_probe] using congrFun he (uRead (R:=R) hq T v)
  refine ⟨y,?_,funext fun x => ?_⟩
  · intro r
    apply Int.cast_injective (α:=ℚ)
    have ev (j : Fin q) : ((rowEval (row r) y j : ℤ) : ℚ) = rowEval (row r) z j := by
      rcases h : row r j with _|⟨v,b⟩
      · simp [rowEval,h]
      · cases b <;> simp [rowEval,h,ey]
    push_cast
    simp only [ev]
    exact hz r
  · apply Int.cast_injective (α:=ℚ)
    rw [u_cast]
    simpa only [ey] using congrFun he x

theorem u_linear {S : Type} [CommRing S] (a b : S) (y z : Fin V → S) (x : Grid q (Fin (UDim q R V))) :
    uW hq T row (fun v => a*y v+b*z v) x = a*uW hq T row y x + b*uW hq T row z x := by
  rcases u_slot hq T row x with e|⟨v,e|e⟩ <;> simp only [e] <;> ring

#print axioms u_slot
#print axioms u_inverse_rat
#print axioms u_inverse_int
#print axioms u_linear
end GQ
