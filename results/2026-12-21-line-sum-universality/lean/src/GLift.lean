import GLiftProd
import GExtend
import IsoForward
import IsoInverse

namespace GQ

abbrev LiftAxes (J : Type) (R V : ℕ) := Sum J (Option (Q4.CAxes R V))

variable {q R V : ℕ} {J : Type} (hq : 4 ≤ q) (row : Q4.RowMap R V)
variable {S T : Type} [CommRing S] [CommRing T]

noncomputable def liftW (y : Fin V → Grid q J → S) (x : Grid q (LiftAxes J R V)) : S :=
  pad hq (Q4.isoW row (fun v => y v (left x))) (right x)

noncomputable def liftProbe (R : ℕ) (v : Fin V) : Grid q (Option (Q4.CAxes R V)) :=
  embedGrid hq (Q4.extend (Q4.join Q4.qlo (Q4.vlo v)) 0)

@[simp] theorem liftW_probe (y : Fin V → Grid q J → S) (v : Fin V) (x : Grid q J) :
    liftW hq row y (join x (liftProbe hq R v)) = y v x := by
  simp only [liftW,left_join,right_join,liftProbe,pad_apply,Q4.isoW_probe]

theorem liftW_slot (z : Grid q (Option (Q4.CAxes R V))) :
    (∀ (S : Type) [CommRing S] (y : Fin V → Grid q J → S) (x : Grid q J),
       liftW hq row y (join x z) = 0) ∨
    ∃ v : Fin V, (∀ (S : Type) [CommRing S] (y : Fin V → Grid q J → S) (x : Grid q J),
       liftW hq row y (join x z) = y v x) ∨
       (∀ (S : Type) [CommRing S] (y : Fin V → Grid q J → S) (x : Grid q J),
       liftW hq row y (join x z) = -y v x) := by
  simp only [liftW, left_join, right_join]
  by_cases hz : z ∈ Set.range (embedGrid hq)
  · obtain ⟨w,rfl⟩ := hz
    simp only [pad_apply]
    rcases Q4.isoW_slot row w with h|⟨v,h|h⟩
    · left; intros; apply h
    · right; exact ⟨v,.inl fun _ _ y x => h _ (fun a => y a x)⟩
    · right; exact ⟨v,.inr fun _ _ y x => h _ (fun a => y a x)⟩
  · left; intros; exact pad_off hq _ hz

theorem liftW_support_iff (y : Fin V → Grid q J → S) (z : Fin V → Grid q J → T) :
    Q4.Supported (liftW hq row y) (liftW hq row z) ↔ ∀ v, Q4.Supported (y v) (z v) := by
  constructor
  · intro h v x hx
    simpa only [liftW_probe] using h (join x (liftProbe hq R v)) (by rw [liftW_probe,hx])
  · intro h x
    rw [← join_left_right x]
    rcases liftW_slot (J := J) hq row (right x) with e|⟨v,e|e⟩
    · intro; apply e
    · simp only [e]; exact h v _
    · simp only [e,neg_eq_zero]; exact h v _

variable [DecidableEq J]
set_option synthInstance.maxSize 256

theorem liftW_lines (y : Fin V → Grid q J → S) (hy : ∀ v, Lines (y v))
    (hr : ∀ x, Q4.RowLaws row (fun v => y v x)) : Lines (liftW hq row y) := by
  apply lines_join_iff.mpr
  constructor
  · intro z i x
    rcases liftW_slot (J := J) hq row z with e|⟨v,e|e⟩
    · simp only [e,Finset.sum_const_zero]
    · simp only [e]; exact hy v i x
    · simp only [e,Finset.sum_neg_distrib,neg_eq_zero]; exact hy v i x
  · intro x
    exact pad_lines hq (four_lines.mpr (Q4.isoW_lines row _ (hr x)))

theorem liftW_inverse (y : Fin V → Grid q J → S)
    (g : Grid q (LiftAxes J R V) → ℚ) (hg : Lines g)
    (hs : Q4.Supported (liftW hq row y) g) :
    ∃ z : Fin V → Grid q J → ℚ, (∀ v, Lines (z v)) ∧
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
    obtain ⟨w,hw,he⟩ := Q4.iso_inverse row _ hl hs'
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

theorem liftW_iff (y : Fin V → Grid q J → S)
    (g : Grid q (LiftAxes J R V) → ℚ) :
    Lines g ∧ Q4.Supported (liftW hq row y) g ↔
    ∃ z : Fin V → Grid q J → ℚ, (∀ v, Lines (z v)) ∧
      (∀ x, Q4.RowLaws row (fun v => z v x)) ∧
      (∀ v, Q4.Supported (y v) (z v)) ∧ g = liftW hq row z := by
  constructor
  · exact fun h => liftW_inverse hq row y g h.1 h.2
  · rintro ⟨z,hz,hr,hs,rfl⟩
    exact ⟨liftW_lines hq row z hz hr, (liftW_support_iff hq row y z).mpr hs⟩

omit [DecidableEq J] in
theorem liftW_magnitudes (y : Fin V → Grid q J → ℤ) :
    Q4.Magnitudes (liftW hq row y) (fun a : Fin V × Grid q J => y a.1 a.2) := by
  constructor
  · intro x
    rw [← join_left_right x]
    rcases liftW_slot (J := J) hq row (right x) with e|⟨v,e|e⟩
    · exact .inl (e _ _ _)
    · exact .inr ⟨(v,left x), by rw [e]⟩
    · exact .inr ⟨(v,left x), by rw [e,abs_neg]⟩
  · rintro ⟨v,x⟩
    exact ⟨join x (liftProbe hq R v), by rw [liftW_probe]⟩

theorem liftW_profile {m H : ℤ} (y : Fin V → Grid q J → ℤ)
    (hl : ∀ v, Lines (y v)) (hr : ∀ x, Q4.RowLaws row (fun v => y v x))
    (hu : ∀ z : Fin V → Grid q J → ℚ, (∀ v, Lines (z v)) →
      (∀ x, Q4.RowLaws row (fun v => z v x)) → (∀ v, Q4.Supported (y v) (z v)) →
      ∃ k : ℚ, ∀ v x, z v x = k * y v x)
    (hp : ∀ d : ℤ, (∀ v x, d ∣ y v x) → IsUnit d)
    (hmin : ∃ v x, |y v x| = m) (hmax : ∃ v x, |y v x| = H)
    (hb : ∀ v x, y v x = 0 ∨ (m ≤ |y v x| ∧ |y v x| ≤ H)) :
    Profile m H (liftW hq row y) := by
  have hl' := liftW_lines hq row y hl hr
  obtain ⟨v,x,hx⟩ := hmin
  obtain ⟨w,t,ht⟩ := hmax
  refine ⟨hl',⟨?_,?_,?_⟩,?_,⟨join x (liftProbe hq R v), by rwa [liftW_probe]⟩,
    ⟨join t (liftProbe hq R w), by rwa [liftW_probe]⟩,?_⟩
  · intro i a
    simpa using congrArg (fun b : ℤ => (b : ℚ)) (hl' i a)
  · intro he
    have hu0 := hp 0 (fun v x => by
      refine ⟨0,?_⟩; simpa only [Pi.zero_apply,liftW_probe,Int.cast_eq_zero,zero_mul] using
        congrFun he (join x (liftProbe hq R v)))
    exact not_isUnit_zero hu0
  · intro g hg hs
    obtain ⟨z,hz,hzr,hzs,rfl⟩ := liftW_inverse hq row y g hg
      (fun a ha => hs a (Int.cast_eq_zero.mpr ha))
    obtain ⟨k,hk⟩ := hu z hz hzr hzs
    refine ⟨k, fun a => ?_⟩
    rw [← join_left_right a]
    rcases liftW_slot (J := J) hq row (right a) with e|⟨i,e|e⟩ <;> simp only [e,hk,Int.cast_zero,mul_zero,Int.cast_neg,mul_neg]
  · intro d hd
    exact hp d (fun v x => by simpa only [liftW_probe] using hd (join x (liftProbe hq R v)))
  · intro a
    rw [← join_left_right a]
    rcases liftW_slot (J := J) hq row (right a) with e|⟨i,e|e⟩
    · exact .inl (e _ _ _)
    · rw [e]; exact hb _ _
    · rw [e,neg_eq_zero,abs_neg]; exact hb _ _

#print axioms liftW_iff
#print axioms liftW_profile
end GQ
