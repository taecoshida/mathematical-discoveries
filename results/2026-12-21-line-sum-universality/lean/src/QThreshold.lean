import QCore

namespace Q4
private theorem split_sign {m a : ℤ} (h : a = 0 ∨ (m ≤ |a| ∧ |a| < 2*m)) :
    (a = 0 ∧ a.sign = 0) ∨ (m ≤ a ∧ a < 2*m ∧ a.sign = 1) ∨
    (m ≤ -a ∧ -a < 2*m ∧ a.sign = -1) := by
  rcases h with rfl | h
  · simp
  rcases lt_trichotomy a 0 with hn | rfl | hp
  · rw [abs_of_neg hn] at h
    exact .inr (.inr ⟨h.1,h.2,Int.sign_eq_neg_one_of_neg hn⟩)
  · simp
  rw [abs_of_pos hp] at h
  exact .inr (.inl ⟨h.1,h.2,Int.sign_eq_one_of_pos hp⟩)

set_option maxHeartbeats 1200000 in
theorem sign_line {m a b c d : ℤ} (hs : a+b+c+d=0)
    (ha : a = 0 ∨ (m ≤ |a| ∧ |a| < 2*m))
    (hb : b = 0 ∨ (m ≤ |b| ∧ |b| < 2*m))
    (hc : c = 0 ∨ (m ≤ |c| ∧ |c| < 2*m))
    (hd : d = 0 ∨ (m ≤ |d| ∧ |d| < 2*m)) :
    a.sign+b.sign+c.sign+d.sign=0 := by
  replace ha := split_sign ha
  replace hb := split_sign hb
  replace hc := split_sign hc
  replace hd := split_sign hd
  omega

theorem strict_threshold {I : Type*} [DecidableEq I] {m H : ℤ} {f : Grid I → ℤ}
    (hp : Profile m H f) (hlt : H < 2*m) : H = 1 := by
  obtain ⟨hl, hc, hprim, ⟨y,hy⟩, ⟨z,hz⟩, hb⟩ := hp
  have hn := abs_nonneg (f z)
  have hm : 0 < m := by omega
  have hbound (x : Grid I) : f x = 0 ∨ (m ≤ |f x| ∧ |f x| < 2*m) :=
    (hb x).imp_right fun h => ⟨h.1,h.2.trans_lt hlt⟩
  have hs : Lines (fun x => ((f x).sign : ℚ)) := by
    intro j x
    dsimp only
    exact_mod_cast sign_line (hl j x) (hbound _) (hbound _) (hbound _) (hbound _)
  have hsupp : Supported (fun x => (f x : ℚ)) (fun x => ((f x).sign : ℚ)) := by
    intro x h
    have hx : f x = 0 := by simpa using h
    simp [hx]
  obtain ⟨k,hk⟩ := hc.2.2 _ hs hsupp
  have hscale (x : Grid I) : (f x).sign * f y = (f y).sign * f x := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, Int.cast_mul, hk x, hk y]
    ring
  have hd (x : Grid I) : m ∣ f x := by
    refine ⟨(f x).sign, ?_⟩
    have hyy : f y ≠ 0 := by intro h; simp [h] at hy; omega
    have hys : (f y).sign ≠ 0 := by
      intro h
      have e := Int.abs_sign_of_ne_zero hyy
      simp [h] at e
    apply mul_left_cancel₀ hys
    rw [← hscale x, ← hy, ← mul_assoc, Int.sign_mul_abs]
    ring
  have hunit := Int.isUnit_iff.mp (hprim m hd)
  have hnz : f y ≠ 0 := by intro h; simp [h] at hy; omega
  rcases hb y with h | h
  · contradiction
  omega

#print axioms strict_threshold
end Q4
