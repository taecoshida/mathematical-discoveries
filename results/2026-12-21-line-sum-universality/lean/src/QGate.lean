import QCore
import Mathlib.Tactic.Abel

namespace Q4

variable {R : Type*} [AddGroup R]

private def gateEntry (w : Fin 4 → R) (i j k : Fin 4) : R :=
  let a := w 0
  let b := w 1
  let c := w 2
  let d := w 3
  ![![![a,0,-a,0], ![-a,a,0,0], ![0,-a,a,0], ![0,0,0,0]],
    ![![b,0,0,-b], ![a,-a,0,0], ![c,a,d,b], ![d,0,-d,0]],
    ![![c,-c,0,0], ![0,c,-c,0], ![-c,0,c,0], ![0,0,0,0]],
    ![![d,c,a,b], ![0,-c,c,0], ![0,0,b,-b], ![-d,0,d,0]]] i j k

def gate (w : Fin 4 → R) (x : Grid (Fin 3)) : R :=
  gateEntry w (x 0) (x 1) (x 2)

def probe (j : Fin 4) : Grid (Fin 3) :=
  ![![0,0,2], ![1,0,3], ![2,0,1], ![1,3,2]] j

def other (j : Fin 4) : Grid (Fin 3) :=
  ![![2,3,3], ![0,3,1], ![0,3,3], ![0,1,3]] j

def qlo : Grid (Fin 3) := ![0,0,0]
def qhi : Grid (Fin 3) := ![3,1,3]
def qprobe (j : Fin 4) : Grid (Fin 3) :=
  ![![0,0,3], ![0,0,3], ![0,0,3], ![0,1,3]] j

def InP (j : Fin 4) (x : Grid (Fin 3)) : Prop :=
  ∀ i, x i = probe j i ∨ x i = other j i

def InQ (x : Grid (Fin 3)) : Prop :=
  ∀ i, x i = qlo i ∨ x i = qhi i

theorem gate_probe (w : Fin 4 → R) (j : Fin 4) : gate w (probe j) = -w j := by
  fin_cases j <;> rfl

theorem gate_slot (w : Fin 4 → R) (j : Fin 4) : gate w ![j,0,0] = w j := by
  fin_cases j <;> rfl

theorem probe_ne_other (j : Fin 4) (i : Fin 3) : probe j i ≠ other j i := by
  fin_cases j <;> fin_cases i <;> decide

theorem qlo_ne_qhi (i : Fin 3) : qlo i ≠ qhi i := by
  fin_cases i <;> decide

theorem probe_inter (j : Fin 4) (x : Grid (Fin 3)) : InP j x ∧ InQ x ↔ x = qprobe j := by
  constructor
  · rintro ⟨hp,hq⟩
    funext i
    have a := hp i
    have b := hq i
    revert a b
    generalize x i = t
    fin_cases j <;> fin_cases i <;> fin_cases t <;> decide
  · rintro rfl
    constructor <;> intro i <;> fin_cases j <;> fin_cases i <;> decide

private theorem coords (x : Grid (Fin 3)) : x = ![x 0,x 1,x 2] := by
  funext i
  fin_cases i <;> rfl

theorem gate_off_probe (w : Fin 4 → R) (j : Fin 4) (x : Grid (Fin 3))
    (hp : InP j x) (hne : x ≠ probe j) : gate w x = 0 := by
  rw [coords x] at hne
  unfold gate
  rcases hp 0 with a|a <;> rcases hp 1 with b|b <;> rcases hp 2 with c|c <;>
    rw [a,b,c] at hne ⊢ <;> fin_cases j <;> first | rfl | exact (hne rfl).elim


private theorem gline0 {A : Type*} [AddMonoid A] {g : Grid (Fin 3) → A}
    (hl : Lines g) (u v : Fin 4) :
    g ![0,u,v] + g ![1,u,v] + g ![2,u,v] + g ![3,u,v] = 0 := by
  have h := hl 0 ![0,u,v]
  have hu (t : Fin 4) : Function.update ![0,u,v] 0 t = ![t,u,v] := by
    funext i
    fin_cases i <;> rfl
  simpa only [hu] using h

private theorem gline1 {A : Type*} [AddMonoid A] {g : Grid (Fin 3) → A}
    (hl : Lines g) (u v : Fin 4) :
    g ![u,0,v] + g ![u,1,v] + g ![u,2,v] + g ![u,3,v] = 0 := by
  have h := hl 1 ![u,0,v]
  have hu (t : Fin 4) : Function.update ![u,0,v] 1 t = ![u,t,v] := by
    funext i
    fin_cases i <;> rfl
  simpa only [hu] using h

private theorem gline2 {A : Type*} [AddMonoid A] {g : Grid (Fin 3) → A}
    (hl : Lines g) (u v : Fin 4) :
    g ![u,v,0] + g ![u,v,1] + g ![u,v,2] + g ![u,v,3] = 0 := by
  have h := hl 2 ![u,v,0]
  have hu (t : Fin 4) : Function.update ![u,v,0] 2 t = ![u,v,t] := by
    funext i
    fin_cases i <;> rfl
  simpa only [hu] using h

set_option maxHeartbeats 900000 in
theorem gate_lines {A : Type*} [AddCommGroup A] (w : Fin 4 → A)
    (h : w 0 + w 1 + w 2 + w 3 = 0) : Lines (gate w) := by
  intro j x
  fin_cases j
  · change gateEntry w 0 (x 1) (x 2) + gateEntry w 1 (x 1) (x 2) + gateEntry w 2 (x 1) (x 2) + gateEntry w 3 (x 1) (x 2) = 0
    generalize x 1 = i
    generalize x 2 = k
    fin_cases i <;> fin_cases k
    · change w 0 + w 1 + w 2 + w 3 = 0
      exact h
    · change 0 + 0 + -w 2 + w 2 = 0
      abel
    · change -w 0 + 0 + 0 + w 0 = 0
      abel
    · change 0 + -w 1 + 0 + w 1 = 0
      abel
    · change -w 0 + w 0 + 0 + 0 = 0
      abel
    · change w 0 + -w 0 + w 2 + -w 2 = 0
      abel
    · change 0 + 0 + -w 2 + w 2 = 0
      abel
    · change 0 + 0 + 0 + 0 = 0
      abel
    · change 0 + w 2 + -w 2 + 0 = 0
      abel
    · change -w 0 + w 0 + 0 + 0 = 0
      abel
    · change w 0 + w 3 + w 2 + w 1 = 0
      rw [← h]; abel
    · change 0 + w 1 + 0 + -w 1 = 0
      abel
    · change 0 + w 3 + 0 + -w 3 = 0
      abel
    · change 0 + 0 + 0 + 0 = 0
      abel
    · change 0 + -w 3 + 0 + w 3 = 0
      abel
    · change 0 + 0 + 0 + 0 = 0
      abel
  · change gateEntry w (x 0) 0 (x 2) + gateEntry w (x 0) 1 (x 2) + gateEntry w (x 0) 2 (x 2) + gateEntry w (x 0) 3 (x 2) = 0
    generalize x 0 = i
    generalize x 2 = k
    fin_cases i <;> fin_cases k
    · change w 0 + -w 0 + 0 + 0 = 0
      abel
    · change 0 + w 0 + -w 0 + 0 = 0
      abel
    · change -w 0 + 0 + w 0 + 0 = 0
      abel
    · change 0 + 0 + 0 + 0 = 0
      abel
    · change w 1 + w 0 + w 2 + w 3 = 0
      rw [← h]; abel
    · change 0 + -w 0 + w 0 + 0 = 0
      abel
    · change 0 + 0 + w 3 + -w 3 = 0
      abel
    · change -w 1 + 0 + w 1 + 0 = 0
      abel
    · change w 2 + 0 + -w 2 + 0 = 0
      abel
    · change -w 2 + w 2 + 0 + 0 = 0
      abel
    · change 0 + -w 2 + w 2 + 0 = 0
      abel
    · change 0 + 0 + 0 + 0 = 0
      abel
    · change w 3 + 0 + 0 + -w 3 = 0
      abel
    · change w 2 + -w 2 + 0 + 0 = 0
      abel
    · change w 0 + w 2 + w 1 + w 3 = 0
      rw [← h]; abel
    · change w 1 + 0 + -w 1 + 0 = 0
      abel
  · change gateEntry w (x 0) (x 1) 0 + gateEntry w (x 0) (x 1) 1 + gateEntry w (x 0) (x 1) 2 + gateEntry w (x 0) (x 1) 3 = 0
    generalize x 0 = i
    generalize x 1 = k
    fin_cases i <;> fin_cases k
    · change w 0 + 0 + -w 0 + 0 = 0
      abel
    · change -w 0 + w 0 + 0 + 0 = 0
      abel
    · change 0 + -w 0 + w 0 + 0 = 0
      abel
    · change 0 + 0 + 0 + 0 = 0
      abel
    · change w 1 + 0 + 0 + -w 1 = 0
      abel
    · change w 0 + -w 0 + 0 + 0 = 0
      abel
    · change w 2 + w 0 + w 3 + w 1 = 0
      rw [← h]; abel
    · change w 3 + 0 + -w 3 + 0 = 0
      abel
    · change w 2 + -w 2 + 0 + 0 = 0
      abel
    · change 0 + w 2 + -w 2 + 0 = 0
      abel
    · change -w 2 + 0 + w 2 + 0 = 0
      abel
    · change 0 + 0 + 0 + 0 = 0
      abel
    · change w 3 + w 2 + w 0 + w 1 = 0
      rw [← h]; abel
    · change 0 + -w 2 + w 2 + 0 = 0
      abel
    · change 0 + 0 + w 1 + -w 1 = 0
      abel
    · change -w 3 + 0 + w 3 + 0 = 0
      abel

/- Arbitrary rational solutions supported on the displayed gate are determined by
the four values on the first line. A zero input also forces its competitor to vanish. -/
set_option maxHeartbeats 1800000 in
theorem gate_span (w : Fin 4 → ℤ) (g : Grid (Fin 3) → ℚ)
    (hl : Lines g) (hs : Supported (gate w) g) :
    ∃ z : Fin 4 → ℚ, z 0 + z 1 + z 2 + z 3 = 0 ∧ Supported w z ∧ g = gate z := by
  let z : Fin 4 → ℚ := fun i => g ![i,0,0]
  refine ⟨z, gline0 hl 0 0, ?_, ?_⟩
  · intro i hi
    exact hs ![i,0,0] ((gate_slot w i).trans hi)
  ·
    have h000 : g ![0,0,0] = z 0 := rfl
    have h001 : g ![0,0,1] = 0 := hs _ rfl
    have h003 : g ![0,0,3] = 0 := hs _ rfl
    have h012 : g ![0,1,2] = 0 := hs _ rfl
    have h013 : g ![0,1,3] = 0 := hs _ rfl
    have h020 : g ![0,2,0] = 0 := hs _ rfl
    have h023 : g ![0,2,3] = 0 := hs _ rfl
    have h030 : g ![0,3,0] = 0 := hs _ rfl
    have h031 : g ![0,3,1] = 0 := hs _ rfl
    have h032 : g ![0,3,2] = 0 := hs _ rfl
    have h033 : g ![0,3,3] = 0 := hs _ rfl
    have h100 : g ![1,0,0] = z 1 := rfl
    have h101 : g ![1,0,1] = 0 := hs _ rfl
    have h102 : g ![1,0,2] = 0 := hs _ rfl
    have h112 : g ![1,1,2] = 0 := hs _ rfl
    have h113 : g ![1,1,3] = 0 := hs _ rfl
    have h131 : g ![1,3,1] = 0 := hs _ rfl
    have h133 : g ![1,3,3] = 0 := hs _ rfl
    have h200 : g ![2,0,0] = z 2 := rfl
    have h202 : g ![2,0,2] = 0 := hs _ rfl
    have h203 : g ![2,0,3] = 0 := hs _ rfl
    have h210 : g ![2,1,0] = 0 := hs _ rfl
    have h213 : g ![2,1,3] = 0 := hs _ rfl
    have h221 : g ![2,2,1] = 0 := hs _ rfl
    have h223 : g ![2,2,3] = 0 := hs _ rfl
    have h230 : g ![2,3,0] = 0 := hs _ rfl
    have h231 : g ![2,3,1] = 0 := hs _ rfl
    have h232 : g ![2,3,2] = 0 := hs _ rfl
    have h233 : g ![2,3,3] = 0 := hs _ rfl
    have h300 : g ![3,0,0] = z 3 := rfl
    have h310 : g ![3,1,0] = 0 := hs _ rfl
    have h313 : g ![3,1,3] = 0 := hs _ rfl
    have h320 : g ![3,2,0] = 0 := hs _ rfl
    have h321 : g ![3,2,1] = 0 := hs _ rfl
    have h331 : g ![3,3,1] = 0 := hs _ rfl
    have h333 : g ![3,3,3] = 0 := hs _ rfl
    have h010 : g ![0,1,0] = -z 0 := by
      have e := gline1 hl 0 0
      simp only [h020, h030, add_zero] at e
      exact (eq_neg_of_add_eq_zero_right e).trans (congrArg Neg.neg h000)
    have h220 : g ![2,2,0] = -z 2 := by
      have e := gline1 hl 2 0
      simp only [h210, h230, add_zero] at e
      exact (eq_neg_of_add_eq_zero_right e).trans (congrArg Neg.neg h200)
    have h330 : g ![3,3,0] = -z 3 := by
      have e := gline1 hl 3 0
      simp only [h310, h320, add_zero] at e
      exact (eq_neg_of_add_eq_zero_right e).trans (congrArg Neg.neg h300)
    have h002 : g ![0,0,2] = -z 0 := by
      have e := gline2 hl 0 0
      simp only [h001, h003, add_zero] at e
      exact (eq_neg_of_add_eq_zero_right e).trans (congrArg Neg.neg h000)
    have h011 : g ![0,1,1] = z 0 := by
      have e := gline2 hl 0 1
      simp only [h012, h013, add_zero] at e
      simpa only [h010, neg_neg] using eq_neg_of_add_eq_zero_right e
    have h103 : g ![1,0,3] = -z 1 := by
      have e := gline2 hl 1 0
      simp only [h101, h102, add_zero] at e
      exact (eq_neg_of_add_eq_zero_right e).trans (congrArg Neg.neg h100)
    have h201 : g ![2,0,1] = -z 2 := by
      have e := gline2 hl 2 0
      simp only [h202, h203, add_zero] at e
      exact (eq_neg_of_add_eq_zero_right e).trans (congrArg Neg.neg h200)
    have h222 : g ![2,2,2] = z 2 := by
      have e := gline2 hl 2 2
      simp only [h221, h223, add_zero] at e
      simpa only [h220, neg_neg] using eq_neg_of_add_eq_zero_right e
    have h332 : g ![3,3,2] = z 3 := by
      have e := gline2 hl 3 3
      simp only [h331, h333, add_zero] at e
      simpa only [h330, neg_neg] using eq_neg_of_add_eq_zero_right e
    have h301 : g ![3,0,1] = z 2 := by
      have e := gline0 hl 0 1
      simp only [h001, h101, add_zero, zero_add] at e
      simpa only [h201, neg_neg] using eq_neg_of_add_eq_zero_right e
    have h302 : g ![3,0,2] = z 0 := by
      have e := gline0 hl 0 2
      simp only [h102, h202, add_zero] at e
      simpa only [h002, neg_neg] using eq_neg_of_add_eq_zero_right e
    have h303 : g ![3,0,3] = z 1 := by
      have e := gline0 hl 0 3
      simp only [h003, h203, add_zero, zero_add] at e
      simpa only [h103, neg_neg] using eq_neg_of_add_eq_zero_right e
    have h110 : g ![1,1,0] = z 0 := by
      have e := gline0 hl 1 0
      simp only [h210, h310, add_zero] at e
      simpa only [h010, neg_neg] using eq_neg_of_add_eq_zero_right e
    have h120 : g ![1,2,0] = z 2 := by
      have e := gline0 hl 2 0
      simp only [h020, h320, add_zero, zero_add] at e
      simpa only [h220, neg_neg] using eq_neg_of_add_eq_zero_left e
    have h130 : g ![1,3,0] = z 3 := by
      have e := gline0 hl 3 0
      simp only [h030, h230, add_zero, zero_add] at e
      simpa only [h330, neg_neg] using eq_neg_of_add_eq_zero_left e
    have h132 : g ![1,3,2] = -z 3 := by
      have e := gline0 hl 3 2
      simp only [h032, h232, add_zero, zero_add] at e
      exact (eq_neg_of_add_eq_zero_left e).trans (congrArg Neg.neg h332)
    have h021 : g ![0,2,1] = -z 0 := by
      have e := gline1 hl 0 1
      simp only [h001, h031, add_zero, zero_add] at e
      exact (eq_neg_of_add_eq_zero_right e).trans (congrArg Neg.neg h011)
    have h022 : g ![0,2,2] = z 0 := by
      have e := gline1 hl 0 2
      simp only [h012, h032, add_zero] at e
      simpa only [h002, neg_neg] using eq_neg_of_add_eq_zero_right e
    have h122 : g ![1,2,2] = z 3 := by
      have e := gline1 hl 1 2
      simp only [h102, h112, add_zero, zero_add] at e
      simpa only [h132, neg_neg] using eq_neg_of_add_eq_zero_left e
    have h123 : g ![1,2,3] = z 1 := by
      have e := gline1 hl 1 3
      simp only [h113, h133, add_zero] at e
      simpa only [h103, neg_neg] using eq_neg_of_add_eq_zero_right e
    have h211 : g ![2,1,1] = z 2 := by
      have e := gline1 hl 2 1
      simp only [h221, h231, add_zero] at e
      simpa only [h201, neg_neg] using eq_neg_of_add_eq_zero_right e
    have h212 : g ![2,1,2] = -z 2 := by
      have e := gline1 hl 2 2
      simp only [h202, h232, add_zero, zero_add] at e
      exact (eq_neg_of_add_eq_zero_left e).trans (congrArg Neg.neg h222)
    have h311 : g ![3,1,1] = -z 2 := by
      have e := gline1 hl 3 1
      simp only [h321, h331, add_zero] at e
      exact (eq_neg_of_add_eq_zero_right e).trans (congrArg Neg.neg h301)
    have h323 : g ![3,2,3] = -z 1 := by
      have e := gline1 hl 3 3
      simp only [h313, h333, add_zero] at e
      exact (eq_neg_of_add_eq_zero_right e).trans (congrArg Neg.neg h303)
    have h111 : g ![1,1,1] = -z 0 := by
      have e := gline2 hl 1 1
      simp only [h112, h113, add_zero] at e
      exact (eq_neg_of_add_eq_zero_right e).trans (congrArg Neg.neg h110)
    have h312 : g ![3,1,2] = z 2 := by
      have e := gline2 hl 3 1
      simp only [h310, h313, add_zero, zero_add] at e
      simpa only [h311, neg_neg] using eq_neg_of_add_eq_zero_right e
    have h322 : g ![3,2,2] = z 1 := by
      have e := gline2 hl 3 2
      simp only [h320, h321, add_zero, zero_add] at e
      simpa only [h323, neg_neg] using eq_neg_of_add_eq_zero_left e
    have h121 : g ![1,2,1] = z 0 := by
      have e := gline0 hl 2 1
      simp only [h221, h321, add_zero] at e
      simpa only [h021, neg_neg] using eq_neg_of_add_eq_zero_right e
    funext x
    rw [coords x]
    generalize x 0 = i
    generalize x 1 = j
    generalize x 2 = k
    fin_cases i <;> fin_cases j <;> fin_cases k
    · exact h000
    · exact h001
    · exact h002
    · exact h003
    · exact h010
    · exact h011
    · exact h012
    · exact h013
    · exact h020
    · exact h021
    · exact h022
    · exact h023
    · exact h030
    · exact h031
    · exact h032
    · exact h033
    · exact h100
    · exact h101
    · exact h102
    · exact h103
    · exact h110
    · exact h111
    · exact h112
    · exact h113
    · exact h120
    · exact h121
    · exact h122
    · exact h123
    · exact h130
    · exact h131
    · exact h132
    · exact h133
    · exact h200
    · exact h201
    · exact h202
    · exact h203
    · exact h210
    · exact h211
    · exact h212
    · exact h213
    · exact h220
    · exact h221
    · exact h222
    · exact h223
    · exact h230
    · exact h231
    · exact h232
    · exact h233
    · exact h300
    · exact h301
    · exact h302
    · exact h303
    · exact h310
    · exact h311
    · exact h312
    · exact h313
    · exact h320
    · exact h321
    · exact h322
    · exact h323
    · exact h330
    · exact h331
    · exact h332
    · exact h333

#print axioms gate_lines
#print axioms gate_span
#print axioms gate_probe
#print axioms gate_off_probe
#print axioms probe_inter

/-- Every table entry is zero or a signed copy of one input. -/
theorem gate_values (w : Fin 4 → R) (x : Grid (Fin 3)) :
    gate w x = 0 ∨ ∃ j, gate w x = w j ∨ gate w x = -w j := by
  unfold gate
  generalize x 0 = a
  generalize x 1 = b
  generalize x 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c
  · exact Or.inr ⟨0, Or.inl rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨0, Or.inr rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨0, Or.inr rfl⟩
  · exact Or.inr ⟨0, Or.inl rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨0, Or.inr rfl⟩
  · exact Or.inr ⟨0, Or.inl rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨1, Or.inl rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨1, Or.inr rfl⟩
  · exact Or.inr ⟨0, Or.inl rfl⟩
  · exact Or.inr ⟨0, Or.inr rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨2, Or.inl rfl⟩
  · exact Or.inr ⟨0, Or.inl rfl⟩
  · exact Or.inr ⟨3, Or.inl rfl⟩
  · exact Or.inr ⟨1, Or.inl rfl⟩
  · exact Or.inr ⟨3, Or.inl rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨3, Or.inr rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨2, Or.inl rfl⟩
  · exact Or.inr ⟨2, Or.inr rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨2, Or.inl rfl⟩
  · exact Or.inr ⟨2, Or.inr rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨2, Or.inr rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨2, Or.inl rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨3, Or.inl rfl⟩
  · exact Or.inr ⟨2, Or.inl rfl⟩
  · exact Or.inr ⟨0, Or.inl rfl⟩
  · exact Or.inr ⟨1, Or.inl rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨2, Or.inr rfl⟩
  · exact Or.inr ⟨2, Or.inl rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨1, Or.inl rfl⟩
  · exact Or.inr ⟨1, Or.inr rfl⟩
  · exact Or.inr ⟨3, Or.inr rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨3, Or.inl rfl⟩
  · exact Or.inl rfl

theorem gate_magnitudes (w : Fin 4 → ℤ) : Magnitudes (gate w) w := by
  constructor
  · intro x
    rcases gate_values w x with hx | ⟨j, hj | hj⟩
    · exact Or.inl hx
    · exact Or.inr ⟨j, by rw [hj]⟩
    · exact Or.inr ⟨j, by rw [hj, abs_neg]⟩
  · intro j
    exact ⟨![j,0,0], by rw [gate_slot]⟩

set_option maxHeartbeats 800000 in
theorem gate_map {A : Type*} [AddGroup A] (w : Fin 4 → R) (f : R → A)
    (hz : f 0 = 0) (hn : ∀ v, f (-v) = -f v) (x : Grid (Fin 3)) :
    gate (fun j => f (w j)) x = f (gate w x) := by
  unfold gate
  generalize x 0 = a
  generalize x 1 = b
  generalize x 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | rfl | exact hz.symm | exact (hn (w 0)).symm | exact (hn (w 1)).symm |
      exact (hn (w 2)).symm | exact (hn (w 3)).symm

theorem gate_scale (w : Fin 4 → ℤ) (k : ℚ) (x : Grid (Fin 3)) :
    gate (fun j => k * (w j : ℚ)) x = k * ((gate w x : ℤ) : ℚ) :=
  gate_map w (fun a => k * (a : ℚ)) (by simp) (by intro v; simp) x

theorem gate_cast (w : Fin 4 → ℤ) (x : Grid (Fin 3)) :
    gate (fun j => (w j : ℚ)) x = ((gate w x : ℤ) : ℚ) :=
  gate_map w (fun a => (a : ℚ)) (by simp) (by intro v; simp) x

#print axioms gate_magnitudes
#print axioms gate_scale
#print axioms gate_cast

end Q4
