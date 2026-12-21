import D14Pack
import D14Iso
namespace GQ
set_option synthInstance.maxSize 512
section Lift
variable {q R V : ℕ} {J : Type} [DecidableEq J] (hq : 4 ≤ q) (row : Q4.RowMap R V)
variable {S T : Type} [CommRing S] [CommRing T]

theorem liftW_inverse_ring (y : Fin V → Grid q J → S)
    (g : Grid q (LiftAxes J R V) → T) (hg : Lines g)
    (hs : Q4.Supported (liftW hq row y) g) :
    ∃ z : Fin V → Grid q J → T, (∀ v, Lines (z v)) ∧
      (∀ x, Q4.RowLaws row (fun v => z v x)) ∧
      (∀ v, Q4.Supported (y v) (z v)) ∧ g = liftW hq row z := by
  let z := fun v x => g (join x (liftProbe hq R v))
  have gl := lines_join_iff.mp hg
  have h (x : Grid q J) : Q4.RowLaws row (fun v => z v x) ∧
      ∀ b, g (join x b) = liftW hq row z (join x b) := by
    let a := fun b => g (join x b)
    have ho : ∀ b ∉ Set.range (embedGrid hq), a b = 0 :=
      fun b hb => hs (join x b) (pad_off hq (Q4.isoW row (fun v => y v x)) hb)
    have hl : Q4.Lines (fun u => a (embedGrid hq u)) :=
      four_lines.mp (fun j t => (sum_on_face hq a ho j t).trans (gl.2 x _ _))
    have hs' : Q4.Supported (Q4.isoMask row) (fun u => a (embedGrid hq u)) := by
      intro u hu
      apply hs
      simp only [liftW,left_join,right_join,pad_apply]
      exact Q4.isoW_supported row _ _ hu
    obtain ⟨w,hw,he⟩ := Q4.iso_inverse_ring row _ hl hs'
    have ew : (fun v => z v x) = w := by
      funext v
      exact (congrFun he (Q4.extend (Q4.join Q4.qlo (Q4.vlo v)) 0)).trans
        (Q4.isoW_probe row v w)
    refine ⟨ew.symm ▸ hw, fun b => ?_⟩
    simp only [liftW,left_join,right_join,ew]
    by_cases hb : b ∈ Set.range (embedGrid hq)
    · obtain ⟨u,rfl⟩ := hb
      rw [pad_apply]; exact congrFun he u
    · rw [pad_off hq _ hb]; exact ho b hb
  have eg : g = liftW hq row z := by
    funext t
    simpa only [join_left_right] using (h (left t)).2 (right t)
  exact ⟨z, fun _ => gl.1 _,fun x => (h x).1,
    (liftW_support_iff hq row y z).mp (eg ▸ hs), eg⟩

theorem liftW_iff_ring (y : Fin V → Grid q J → S)
    (g : Grid q (LiftAxes J R V) → T) :
    Lines g ∧ Q4.Supported (liftW hq row y) g ↔
    ∃ z : Fin V → Grid q J → T, (∀ v, Lines (z v)) ∧
      (∀ x, Q4.RowLaws row (fun v => z v x)) ∧
      (∀ v, Q4.Supported (y v) (z v)) ∧ g = liftW hq row z := by
  constructor
  · exact fun h => liftW_inverse_ring hq row y g h.1 h.2
  · rintro ⟨z,hz,hr,hs,rfl⟩
    exact ⟨liftW_lines hq row z hz hr, (liftW_support_iff hq row y z).mpr hs⟩

end Lift

variable {q R V : ℕ} (hq : 4 ≤ q) (T : RingTile q)
  (row : Fin R → Fin q → Option (Fin V × Bool)) {S : Type} [CommRing S]

/-- Every supported line-kernel vector comes from a row solution, including
over rings with zero divisors. The integer mask is independent of the ring. -/
theorem u_inverse_ring (g : Grid q (Fin (UDim q R V)) → S)
    (hg : Lines g) (hs : Q4.Supported (uMask hq T.toFullTile row) g) :
    ∃ y : Fin V → S, RowLaws row y ∧ g = uW hq T.toFullTile row y := by
  let e := uAxes q R V
  obtain ⟨z,hzl,hzr,hzs,he⟩ := liftW_inverse_ring hq (assembleRow row (T.toTile.sign row))
    (T.packG row (fun _ => (1:ℤ))) (fun x => g (x ∘ e.symm))
    (Rec.lines_reindex e.symm hg) (fun x hx => hs _ (by
      simpa [uMask,uW,e,Function.comp_def] using hx))
  have hs' : ∀ v, Q4.Supported (T.toTile.pack row (fun _ => 1) v) (z v) := by
    simpa only [T.packG_int] using hzs
  obtain ⟨hy,hz⟩ := T.pack_inverse_ring row z hzl hzr hs'
  refine ⟨_,hy,funext fun x => ?_⟩
  rw [hz] at he
  simpa [uW,e,Function.comp_def] using congrFun he (x ∘ e)

/-- The unique preimage is obtained by reading the same coordinates in every ring. -/
theorem u_inverse_read_ring (g : Grid q (Fin (UDim q R V)) → S)
    (hg : Lines g) (hs : Q4.Supported (uMask hq T.toFullTile row) g) :
    let y := fun v : Fin V => g (uRead (R:=R) hq T.toFullTile v)
    RowLaws row y ∧ g = uW hq T.toFullTile row y := by
  obtain ⟨y,hy,rfl⟩ := u_inverse_ring hq T row g hg hs
  simpa only [u_probe] using And.intro hy (rfl : uW hq T.toFullTile row y = _)

#print axioms u_inverse_ring
#print axioms u_inverse_read_ring
end GQ
