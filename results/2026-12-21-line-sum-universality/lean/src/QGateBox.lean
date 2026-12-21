import QGate
import QProduct

namespace Q4

variable {R : Type*} [CommRing R]

def qbox (x : Grid (Fin 3)) : R := box qlo qhi x
def pbox (j : Fin 4) (x : Grid (Fin 3)) : R := box (probe j) (other j) x

def pqSign (j : Fin 4) : R := if j.val < 2 then 1 else -1

theorem qbox_lines : Lines (qbox (R := R)) := box_lines qlo qhi qlo_ne_qhi

theorem pbox_lines (j : Fin 4) : Lines (pbox (R := R) j) :=
  box_lines (probe j) (other j) (probe_ne_other j)

theorem qbox_abs (x : Grid (Fin 3)) : (qbox x : ℤ) = 0 ∨ |(qbox x : ℤ)| = 1 :=
  box_abs qlo qhi x

theorem pbox_abs (j : Fin 4) (x : Grid (Fin 3)) :
    (pbox j x : ℤ) = 0 ∨ |(pbox j x : ℤ)| = 1 :=
  box_abs (probe j) (other j) x

@[simp] theorem pbox_probe (j : Fin 4) : (pbox j (probe j) : R) = 1 :=
  box_at_lo _ _

@[simp] theorem qbox_qlo : (qbox qlo : R) = 1 := box_at_lo _ _

theorem pqSign_sq (j : Fin 4) : (pqSign j : R) * pqSign j = 1 := by
  unfold pqSign
  split <;> simp

theorem pqSign_ne [Nontrivial R] (j : Fin 4) : (pqSign j : R) ≠ 0 := by
  unfold pqSign
  split <;> simp

theorem pbox_qprobe (j : Fin 4) :
    (pbox j (qprobe j) : R) = pqSign j * qbox (qprobe j) := by
  fin_cases j <;>
    norm_num [pbox, qbox, box, Fin.prod_univ_three, pair, qlo, qhi, qprobe, probe, other, pqSign]

variable [NoZeroDivisors R] [Nontrivial R]

theorem pbox_ne_iff (j : Fin 4) (x : Grid (Fin 3)) :
    (pbox j x : R) ≠ 0 ↔ InP j x := by
  rw [pbox, ne_eq, box_zero]
  simp only [InP, not_exists, not_and_or, ne_eq, not_not]

theorem qbox_ne_iff (x : Grid (Fin 3)) : (qbox x : R) ≠ 0 ↔ InQ x := by
  rw [qbox, ne_eq, box_zero]
  simp only [InQ, not_exists, not_and_or, ne_eq, not_not]

theorem pbox_qbox_overlap (j : Fin 4) (x : Grid (Fin 3)) :
    (pbox j x : R) ≠ 0 ∧ (qbox x : R) ≠ 0 ↔ x = qprobe j := by
  rw [pbox_ne_iff, qbox_ne_iff, probe_inter]

theorem qbox_qprobe_ne (j : Fin 4) : (qbox (qprobe j) : R) ≠ 0 :=
  ((pbox_qbox_overlap (R := R) j _).mpr rfl).2

theorem pbox_qprobe_ne (j : Fin 4) : (pbox j (qprobe j) : R) ≠ 0 :=
  ((pbox_qbox_overlap (R := R) j _).mpr rfl).1

theorem pbox_gate_overlap (w : Fin 4 → R) (j : Fin 4) (x : Grid (Fin 3))
    (hp : (pbox j x : R) ≠ 0) (hg : gate w x ≠ 0) : x = probe j :=
  by_contra fun h => hg (gate_off_probe w j x ((pbox_ne_iff j x).mp hp) h)

theorem pbox_gate_identity (w : Fin 4 → R) (j : Fin 4) (x : Grid (Fin 3))
    (hp : (pbox j x : R) ≠ 0) (hg : gate w x ≠ 0) :
    gate w x = -w j * pbox j x := by
  rw [pbox_gate_overlap w j x hp hg, gate_probe, pbox_probe, mul_one]

theorem pbox_qbox_identity (j : Fin 4) (x : Grid (Fin 3))
    (hp : (pbox j x : R) ≠ 0) (hq : (qbox x : R) ≠ 0) :
    (pbox j x : R) = pqSign j * qbox x := by
  rw [(pbox_qbox_overlap j x).mp ⟨hp,hq⟩, pbox_qprobe]

/-- Subtract the scalar fixed at the low endpoint. The remainder vanishes
by induction on the coordinates where a point can differ from that endpoint. -/
theorem signed_box_span {I : Type*} [Fintype I] [DecidableEq I] (lo hi : Grid I)
    (he : ∀ i, lo i ≠ hi i) (g : Grid I → ℚ) (hl : Lines g)
    (hs : Supported (box (R := ℤ) lo hi) g) (x : Grid I) :
    g x = g lo * (box lo hi x : ℚ) := by
  let f := fun y => g y - g lo * (box lo hi y : ℚ)
  have hf : Lines f := by
    intro i y
    simp only [f, sub_add_sub_comm, ← mul_add, hl i y, box_lines (R := ℚ) lo hi he i y,
      mul_zero, sub_zero]
  have hu (y : Grid I) (i : I) (ha : y i ≠ lo i) (hb : y i ≠ hi i) : f y = 0 := by
    have e : (box lo hi y : ℤ) = 0 := box_zero.mpr ⟨i,ha,hb⟩
    have d : (box lo hi y : ℚ) = 0 := box_zero.mpr ⟨i,ha,hb⟩
    simp [f, hs y e, d]
  have vanish (s : Finset I) (y : Grid I) (hy : ∀ i ∉ s, y i = lo i) : f y = 0 := by
    induction s using Finset.induction_on generalizing y with
    | empty =>
      have h : y = lo := funext (fun i => hy i (by simp))
      simp [h,f]
    | @insert i s _ ih =>
      have h0 : f (Function.update y i (lo i)) = 0 := by
        apply ih
        intro a ha
        by_cases h : a = i
        · subst a; simp
        · rw [Function.update_of_ne h]
          exact hy a (by simp [h,ha])
      by_cases h : y i = lo i
      · rwa [← h, Function.update_eq_self] at h0
      by_cases h' : y i = hi i
      · have sum : ∑ t : Fin 4, f (Function.update y i t) = 0 := by
          rw [Fin.sum_univ_four]
          exact hf i y
        rw [Finset.sum_eq_single_of_mem (y i) (Finset.mem_univ _), Function.update_eq_self] at sum
        · exact sum
        · intro t _ ht
          by_cases htl : t = lo i
          · rwa [htl]
          · exact hu _ i (by simpa using htl) (by simpa [h'] using ht)
      · exact hu y i h h'
  exact sub_eq_zero.mp (vanish Finset.univ x (by simp))

theorem qbox_span (g : Grid (Fin 3) → ℚ) (hl : Lines g) (hs : Supported (qbox (R := ℤ)) g)
    (x : Grid (Fin 3)) : g x = g qlo * (qbox x : ℚ) :=
  signed_box_span qlo qhi qlo_ne_qhi g hl hs x

theorem pbox_span (j : Fin 4) (g : Grid (Fin 3) → ℚ) (hl : Lines g)
    (hs : Supported (pbox (R := ℤ) j) g) (x : Grid (Fin 3)) :
    g x = g (probe j) * (pbox j x : ℚ) :=
  signed_box_span (probe j) (other j) (probe_ne_other j) g hl hs x

#print axioms qbox_lines
#print axioms pbox_lines
#print axioms qbox_abs
#print axioms pbox_abs
#print axioms pbox_qprobe
#print axioms pbox_gate_identity
#print axioms pbox_qbox_identity
#print axioms qbox_span
#print axioms pbox_span
end Q4
