import GLift

namespace GQ
set_option synthInstance.maxSize 512
variable {q R V : ℕ} {J : Type} (hq : 4 ≤ q) (row : Q4.RowMap R V)
variable {S : Type} [CommRing S]

theorem liftW_coord (x : Grid q (LiftAxes J R V)) :
    (∀ (S : Type) [CommRing S] (y : Fin V → Grid q J → S), liftW hq row y x = 0) ∨
    ∃ v : Fin V, ∃ t : Grid q J,
      (∀ (S : Type) [CommRing S] (y : Fin V → Grid q J → S), liftW hq row y x = y v t) ∨
      (∀ (S : Type) [CommRing S] (y : Fin V → Grid q J → S), liftW hq row y x = -y v t) := by
  rw [← join_left_right x]
  rcases liftW_slot (J:=J) hq row (right x) with h|⟨v,h|h⟩
  · exact .inl fun _ _ y => h _ y _
  · exact .inr ⟨v,left x,.inl fun _ _ y => h _ y _⟩
  · exact .inr ⟨v,left x,.inr fun _ _ y => h _ y _⟩

theorem liftW_cast (y : Fin V → Grid q J → ℤ) (x : Grid q (LiftAxes J R V)) :
    ((liftW hq row y x : ℤ) : ℚ) = liftW hq row (fun v t => (y v t : ℚ)) x := by
  rcases liftW_coord hq row x with e|⟨v,t,e|e⟩ <;> simp only [e,Int.cast_zero,Int.cast_neg]

theorem liftW_linear (a b : S) (y z : Fin V → Grid q J → S)
    (x : Grid q (LiftAxes J R V)) :
    liftW hq row (fun v t => a*y v t+b*z v t) x =
      a*liftW hq row y x+b*liftW hq row z x := by
  rcases liftW_coord hq row x with e|⟨v,t,e|e⟩ <;> simp only [e] <;> ring

variable [DecidableEq J]

theorem liftW_inverse_int (y : Fin V → Grid q J → S)
    (g : Grid q (LiftAxes J R V) → ℤ) (hg : Lines g)
    (hs : Q4.Supported (liftW hq row y) g) :
    ∃ z : Fin V → Grid q J → ℤ, (∀ v, Lines (z v)) ∧
      (∀ x, Q4.RowLaws row (fun v => z v x)) ∧
      (∀ v, Q4.Supported (y v) (z v)) ∧ g = liftW hq row z := by
  obtain ⟨w,_,hr,_,he⟩ := liftW_inverse hq row y (fun x => (g x : ℚ))
    (fun i x => by simpa using congrArg (fun b : ℤ => (b : ℚ)) (hg i x))
    (fun x hx => Int.cast_eq_zero.mpr (hs x hx))
  let z := fun v x => g (join x (liftProbe hq R v))
  have ez (v : Fin V) (x : Grid q J) : (z v x : ℚ) = w v x := by
    simpa only [z,liftW_probe] using congrFun he (join x (liftProbe hq R v))
  have eg : g = liftW hq row z := by
    funext x
    apply Int.cast_injective (α:=ℚ)
    rw [liftW_cast]
    simpa only [ez] using congrFun he x
  refine ⟨z,fun _ => (lines_join_iff.mp hg).1 _,?_,
    (liftW_support_iff hq row y z).mp (eg ▸ hs),eg⟩
  intro x r
  have ev (j : Fin 4) : ((Q4.rowEval (row r) (fun v => z v x) j : ℤ) : ℚ) =
      Q4.rowEval (row r) (fun v => w v x) j := by
    rcases h : row r j with _|⟨v,b⟩
    · simp [Q4.rowEval,h]
    · cases b <;> simp [Q4.rowEval,h,ez]
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [ev,ev,ev,ev]
  exact hr x r

theorem liftW_iff_int (y : Fin V → Grid q J → S)
    (g : Grid q (LiftAxes J R V) → ℤ) :
    Lines g ∧ Q4.Supported (liftW hq row y) g ↔
    ∃ z : Fin V → Grid q J → ℤ, (∀ v, Lines (z v)) ∧
      (∀ x, Q4.RowLaws row (fun v => z v x)) ∧
      (∀ v, Q4.Supported (y v) (z v)) ∧ g = liftW hq row z := by
  constructor
  · exact fun h => liftW_inverse_int hq row y g h.1 h.2
  · rintro ⟨z,hz,hr,hs,rfl⟩
    exact ⟨liftW_lines hq row z hz hr, (liftW_support_iff hq row y z).mpr hs⟩

end GQ
