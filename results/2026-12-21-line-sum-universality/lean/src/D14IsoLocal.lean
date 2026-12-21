import IsoInverse
namespace Q4
open Finset
open scoped BigOperators
private theorem coords (x : Grid (Fin 3)) : x = ![x 0,x 1,x 2] := by
  funext i
  fin_cases i <;> rfl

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

set_option maxHeartbeats 1800000 in
theorem gate_span_ring {A : Type*} [AddCommGroup A] (w : Fin 4 → ℤ) (g : Grid (Fin 3) → A)
    (hl : Lines g) (hs : Supported (gate w) g) :
    ∃ z : Fin 4 → A, z 0 + z 1 + z 2 + z 3 = 0 ∧ Supported w z ∧ g = gate z := by
  let z : Fin 4 → A := fun i => g ![i,0,0]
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

theorem pair_span_ring {A : Type*} [CommRing A] (lo hi : Fin 4) (hne : lo ≠ hi) (h : Fin 4 → A)
    (hl : h 0 + h 1 + h 2 + h 3 = 0) (hs : ∀ t, t ≠ lo → t ≠ hi → h t = 0)
    (t : Fin 4) : h t = h lo * pair lo hi t := by
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have h3 := hs 3
  have hneg : h hi = -h lo := by
    fin_cases lo <;> fin_cases hi <;> simp_all <;> first | exact eq_neg_of_add_eq_zero_left hl | exact eq_neg_of_add_eq_zero_right hl
  by_cases ht : t = lo
  · subst t; simp
  · by_cases ht' : t = hi
    · subst t; rw [pair_hi hne, hneg, mul_neg_one]
    · rw [hs _ ht ht', pair_else ht ht', mul_zero]


section
variable {I B R : Type*} [DecidableEq I] [DecidableEq B] [Fintype B] [CommRing R]
theorem tensor_span_ring {A : Type*} [CommRing A] (f : Grid I → R) (lo hi : Grid B)
    (hne : ∀ b, lo b ≠ hi b)
    (g : Grid (Sum I B) → A) (hl : Lines g)
    (hs : Supported (tensor f (box lo hi)) g) :
    ∃ z : Grid I → A, Lines z ∧ Supported f z ∧ g = tensor z (box lo hi) := by
  classical
  let z := fun a : Grid I => g (join a lo)
  refine ⟨z, ?_, ?_, ?_⟩
  · intro i a
    simp only [z, join_update_left]
    exact hl (Sum.inl i) (join a lo)
  · intro a ha
    apply hs
    simp [tensor_join,ha]
  · have rel (a : Grid I) (y : Grid B) (b : B) (t : Fin 4) :
        g (join a (Function.update y b t)) =
          g (join a (Function.update y b (lo b))) * pair (lo b) (hi b) t := by
      apply pair_span_ring (lo b) (hi b) (hne b) (fun t => g (join a (Function.update y b t)))
      · simpa only [join_update_right] using hl (Sum.inr b) (join a y)
      · intro t h₁ h₂
        apply hs
        simp only [tensor_join,box_update,pair_else h₁ h₂, zero_mul, mul_zero]
    funext x
    let a := left x
    let y := right x
    have hx : join a y = x := join_left_right x
    change g x = z a * box lo hi y
    rw [← hx]
    -- Starting at the low corner, update one coordinate at a time.
    let u (s : Finset B) : Grid B := fun b => if b ∈ s then y b else lo b
    have hu (s : Finset B) :
        g (join a (u s)) = z a * ∏ b ∈ s, pair (lo b) (hi b) (y b) := by
      induction s using Finset.induction_on with
      | empty =>
        have hu0 : u ∅ = lo := by funext b; simp [u]
        simp [hu0,z]
      | @insert b s hb ih =>
        have hui : u (insert b s) = Function.update (u s) b (y b) := by
          funext j
          by_cases hj : j = b
          · subst j; simp [u]
          · simp [u, hj]
        have hul : Function.update (u s) b (lo b) = u s := by
          have h0 : u s b = lo b := by simp [u,hb]
          rw [← h0, Function.update_eq_self]
        rw [hui, rel, hul, ih, Finset.prod_insert hb]
        ring
    have huf : u Finset.univ = y := by funext b; simp [u]
    simpa only [huf, box] using hu Finset.univ


theorem box_span_ring {A : Type*} [CommRing A] (lo hi : Grid B) (hne : ∀ b, lo b ≠ hi b)
    (g : Grid B → A) (hg : Lines g) (hs : Supported (fun x => (box lo hi x : R)) g) :
    ∃ c : A, ∀ x, g x = c * box lo hi x := by
  classical
  refine ⟨g lo,?_⟩
  intro y
  have rel (x : Grid B) (b : B) (t : Fin 4) :
      g (Function.update x b t) = g (Function.update x b (lo b)) * pair (lo b) (hi b) t := by
    apply pair_span_ring (lo b) (hi b) (hne b) (fun t => g (Function.update x b t))
    · exact hg b x
    · intro t h₁ h₂
      apply hs
      simp only [box_update,pair_else h₁ h₂, zero_mul]
  let u (s : Finset B) : Grid B := fun b => if b ∈ s then y b else lo b
  have hu (s : Finset B) :
      g (u s) = g lo * ∏ b ∈ s, pair (lo b) (hi b) (y b) := by
    induction s using Finset.induction_on with
    | empty =>
      have h0 : u ∅ = lo := by funext b; simp [u]
      simp [h0]
    | @insert b s hb ih =>
      have h1 : u (insert b s) = Function.update (u s) b (y b) := by
        funext j
        by_cases hj : j = b
        · subst j; simp [u]
        · simp [u,hj]
      have h2 : Function.update (u s) b (lo b) = u s := by
        have h0 : u s b = lo b := by simp [u,hb]
        rw [← h0, Function.update_eq_self]
      rw [h1,rel,h2,ih,Finset.prod_insert hb]
      ring
  have huf : u Finset.univ = y := by funext b; simp [u]
  simpa only [huf,box] using hu Finset.univ

end
#print axioms gate_span_ring
#print axioms tensor_span_ring
#print axioms box_span_ring
end Q4
