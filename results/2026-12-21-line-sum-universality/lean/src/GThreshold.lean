import GCore
namespace GQ

private theorem count_signs {q : ℕ} {m H : ℤ} (v : Fin q → ℤ)
    (hb : ∀ i, v i = 0 ∨ (m ≤ |v i| ∧ |v i| ≤ H)) (s : Finset (Fin q)) :
    ∃ p n : ℤ, 0 ≤ p ∧ 0 ≤ n ∧ p+n ≤ (s.card : ℤ) ∧
      (∑ i ∈ s, (v i).sign) = p-n ∧
      p*m-n*H ≤ (∑ i ∈ s, v i) ∧ (∑ i ∈ s, v i) ≤ p*H-n*m := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨p,n,hp,hn,hc,hs,hl,hu⟩ := ih
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Finset.sum_insert ha]
    push_cast
    have h := hb a
    rcases lt_trichotomy (v a) 0 with hneg | hzero | hpos
    · rw [abs_of_neg hneg] at h
      rw [Int.sign_eq_neg_one_of_neg hneg]
      refine ⟨p,n+1,?_⟩
      simp only [add_mul, one_mul]
      omega
    · rw [hzero, Int.sign_zero]
      exact ⟨p,n,by omega⟩
    · rw [abs_of_pos hpos] at h
      rw [Int.sign_eq_one_of_pos hpos]
      refine ⟨p+1,n,?_⟩
      simp only [add_mul, one_mul]
      omega

theorem sign_line {q : ℕ} {m H : ℤ} (v : Fin q → ℤ)
    (hs : ∑ i, v i = 0) (hb : ∀ i, v i = 0 ∨ (m ≤ |v i| ∧ |v i| ≤ H))
    (hm : 0 < m) (hmH : m ≤ H)
    (hlt : (((q-1)/2 : ℕ) : ℤ)*H < ((((q-1)/2 : ℕ) : ℤ)+1)*m) :
    ∑ i, (v i).sign = 0 := by
  obtain ⟨p,n,hp,hn,hc,he,hl,hu⟩ := count_signs v hb Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hc
  rw [hs] at hl hu
  have aux (a b : ℤ) (hc : a+b ≤ (q : ℤ)) (hab : a < b) (h : b*m ≤ a*H) : False := by
    have ha : a ≤ (((q-1)/2 : ℕ) : ℤ) := by omega
    have hab' : a+1 ≤ b := by omega
    nlinarith only [hlt,h,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hmH),
      mul_le_mul_of_nonneg_right hab' hm.le]
  rcases lt_trichotomy p n with h|h|h
  · exact (aux p n hc h (by omega)).elim
  · omega
  · exact (aux n p (by omega) h (by omega)).elim

theorem strict_threshold {q : ℕ} {I : Type*} [DecidableEq I] {m H : ℤ} {f : Grid q I → ℤ}
    (hp : Profile m H f) (hlt : (((q-1)/2 : ℕ) : ℤ)*H < ((((q-1)/2 : ℕ) : ℤ)+1)*m) :
    H = 1 := by
  obtain ⟨hl, hc, hprim, ⟨y,hy⟩, ⟨z,hz⟩, hb⟩ := hp
  have hn : 0 ≤ H := hz ▸ abs_nonneg (f z)
  have hm : 0 < m := by
    have hr : 0 ≤ (((q-1)/2 : ℕ) : ℤ) := by omega
    by_contra! h
    exact (not_lt_of_ge (le_trans (mul_nonpos_of_nonneg_of_nonpos (by omega) h)
      (mul_nonneg hr hn))) hlt
  have hmH : m ≤ H := by
    rcases hb y with h|h
    · simp [h] at hy; omega
    · omega
  have hs : Lines (fun x => ((f x).sign : ℚ)) := by
    intro j x
    have he := sign_line (fun t => f (Function.update x j t)) (hl j x)
      (fun _ => hb _) hm hmH hlt
    simpa using congrArg (fun a : ℤ => (a : ℚ)) he
  have hsupp : Q4.Supported (fun x => (f x : ℚ)) (fun x => ((f x).sign : ℚ)) := by
    intro x h
    have hx : f x = 0 := by simpa using h
    simp [hx]
  obtain ⟨k,hk⟩ := hc.2.2 _ hs hsupp
  have hscale (x : Grid q I) : (f x).sign * f y = (f y).sign * f x := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, Int.cast_mul, hk x, hk y]
    ring
  have hd (x : Grid q I) : m ∣ f x := by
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
  have hzn : f z ≠ 0 := by intro h; simp [h] at hz; omega
  have he := hscale z
  rcases lt_or_gt_of_ne hzn with hz₁|hz₁ <;> rcases lt_or_gt_of_ne hnz with hy₁|hy₁
  all_goals
    first | rw [abs_of_neg hz₁] at hz | rw [abs_of_pos hz₁] at hz
    first | rw [abs_of_neg hy₁] at hy | rw [abs_of_pos hy₁] at hy
    simp [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, hz₁, hy₁] at he
    omega

#print axioms strict_threshold
end GQ
