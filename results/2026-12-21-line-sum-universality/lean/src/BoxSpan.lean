import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
A block is four ternary axes. All coefficients are arbitrary elements of
a commutative ring. In particular no positivity or denominator bound is used.
-/
namespace LRBox
abbrev C := Fin 3
abbrev Q := C × C × C × C
variable {R : Type*} [CommRing R]

/-- The four families of zero line sums. -/
structure Lines (f : Q → R) : Prop where
  A (b c d : C) : f (0,b,c,d) + f (1,b,c,d) + f (2,b,c,d) = 0
  B (a c d : C) : f (a,0,c,d) + f (a,1,c,d) + f (a,2,c,d) = 0
  C' (a b d : C) : f (a,b,0,d) + f (a,b,1,d) + f (a,b,2,d) = 0
  D (a b c : C) : f (a,b,c,0) + f (a,b,c,1) + f (a,b,c,2) = 0

def Rainbow (x : Q) : Prop :=
  ∀ i : C, x.1 = i ∨ x.2.1 = i ∨ x.2.2.1 = i ∨ x.2.2.2 = i

structure Good (f : Q → R) : Prop extends Lines f where
  vanish (x : Q) : Rainbow x → f x = 0

def v (i t : C) : R := if t = i then 0 else if t = i + 1 then 1 else -1

def power (i : C) (x : Q) : R :=
  v i x.1 * v i x.2.1 * v i x.2.2.1 * v i x.2.2.2

def probe (i : C) : Q := (i+1, i+1, i+2, i+2)

theorem isolate (i j : C) : power (R := R) i (probe j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [power, v, probe, C, Fin.reduceFinMk]

private theorem v_sum (i : C) : v (R := R) i 0 + v i 1 + v i 2 = 0 := by
  fin_cases i <;> simp [v, C, Fin.reduceFinMk]

theorem power_good (i : C) : Good (power (R := R) i) := by
  have h := v_sum (R := R) i
  constructor
  · constructor
    · intro b c d
      have hh := congrArg (fun t : R => t * v i b * v i c * v i d) h
      simpa only [power, add_mul, zero_mul] using hh
    · intro a c d
      have hh := congrArg (fun t : R => v i a * t * v i c * v i d) h
      simpa only [power, mul_add, add_mul, zero_mul, mul_zero] using hh
    · intro a b d
      have hh := congrArg (fun t : R => v i a * v i b * t * v i d) h
      simpa only [power, mul_add, add_mul, zero_mul, mul_zero] using hh
    · intro a b c
      have hh := congrArg (fun t : R => v i a * v i b * v i c * t) h
      simpa only [power, mul_add, mul_zero] using hh
  · intro x hx
    rcases hx i with e | e | e | e <;> simp [power, e, v]

theorem Good.smul {f : Q → R} (h : Good f) (r : R) : Good (fun x => r * f x) := by
  constructor
  · constructor
    · intro b c d
      rw [← mul_add, ← mul_add, h.A, mul_zero]
    · intro a c d
      rw [← mul_add, ← mul_add, h.B, mul_zero]
    · intro a b d
      rw [← mul_add, ← mul_add, h.C', mul_zero]
    · intro a b c
      rw [← mul_add, ← mul_add, h.D, mul_zero]
  · intro x hx
    rw [h.vanish x hx, mul_zero]

theorem Good.sum {ι : Type*} (s : Finset ι) {f : ι → Q → R} (h : ∀ i, Good (f i)) :
    Good (fun x => ∑ i ∈ s, f i x) := by
  constructor
  · constructor
    · intro b c d
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => (h i).A b c d
    · intro a c d
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => (h i).B a c d
    · intro a b d
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => (h i).C' a b d
    · intro a b c
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => (h i).D a b c
  · intro x hx
    exact Finset.sum_eq_zero fun i _ => (h i).vanish x hx

theorem Good.sub {f g : Q → R} (hf : Good f) (hg : Good g) :
    Good (fun x => f x - g x) := by
  constructor
  · constructor
    · intro b c d
      rw [sub_add_sub_comm, sub_add_sub_comm, hf.A, hg.A, sub_self]
    · intro a c d
      rw [sub_add_sub_comm, sub_add_sub_comm, hf.B, hg.B, sub_self]
    · intro a b d
      rw [sub_add_sub_comm, sub_add_sub_comm, hf.C', hg.C', sub_self]
    · intro a b c
      rw [sub_add_sub_comm, sub_add_sub_comm, hf.D, hg.D, sub_self]
  · intro x hx
    rw [hf.vanish x hx, hg.vanish x hx, sub_self]

private theorem get0 {a b c : R} (h : a + b + c = 0) (hb : b = 0) (hc : c = 0) :
    a = 0 := by simpa [hb, hc] using h

private theorem get1 {a b c : R} (h : a + b + c = 0) (ha : a = 0) (hc : c = 0) :
    b = 0 := by simpa [ha, hc] using h

private theorem extend_line (f : C → R) (h : f 0 + f 1 + f 2 = 0)
    (h0 : f 0 = 0) (h1 : f 1 = 0) (i : C) : f i = 0 := by
  have h2 : f 2 = 0 := by simpa [h0, h1] using h
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Three samples determine a block. First connect the 14 nonconstant
binary words by lines with a rainbow endpoint. The other two samples
then determine both constant binary words, so all 81 entries are fixed. -/
theorem Good.zero {f : Q → R} (hf : Good f) (hz : ∀ i, f (probe i) = 0)
    (x : Q) : f x = 0 := by
  have h0011 : f (0,0,1,1) = 0 := hz 2
  have h1122 : f (1,1,2,2) = 0 := hz 0
  have h2200 : f (2,2,0,0) = 0 := hz 1
  have h1011 := get1 (hf.A 0 1 1) h0011
    (hf.vanish (2,0,1,1) (by unfold Rainbow; decide))
  have h0111 := get1 (hf.B 0 1 1) h0011
    (hf.vanish (0,2,1,1) (by unfold Rainbow; decide))
  have h0001 := get0 (hf.C' 0 0 1) h0011
    (hf.vanish (0,0,2,1) (by unfold Rainbow; decide))
  have h0010 := get0 (hf.D 0 0 1) h0011
    (hf.vanish (0,0,1,2) (by unfold Rainbow; decide))
  have h1001 := get0 (hf.C' 1 0 1) h1011
    (hf.vanish (1,0,2,1) (by unfold Rainbow; decide))
  have h1010 := get0 (hf.D 1 0 1) h1011
    (hf.vanish (1,0,1,2) (by unfold Rainbow; decide))
  have h0101 := get0 (hf.C' 0 1 1) h0111
    (hf.vanish (0,1,2,1) (by unfold Rainbow; decide))
  have h0110 := get0 (hf.D 0 1 1) h0111
    (hf.vanish (0,1,1,2) (by unfold Rainbow; decide))
  have h1101 := get1 (hf.B 1 0 1) h1001
    (hf.vanish (1,2,0,1) (by unfold Rainbow; decide))
  have h1000 := get0 (hf.D 1 0 0) h1001
    (hf.vanish (1,0,0,2) (by unfold Rainbow; decide))
  have h1110 := get1 (hf.B 1 1 0) h1010
    (hf.vanish (1,2,1,0) (by unfold Rainbow; decide))
  have h0100 := get0 (hf.D 0 1 0) h0101
    (hf.vanish (0,1,0,2) (by unfold Rainbow; decide))
  have h1100 := get0 (hf.D 1 1 0) h1101
    (hf.vanish (1,1,0,2) (by unfold Rainbow; decide))
  have h2000 := get0 (hf.B 2 0 0)
    (hf.vanish (2,1,0,0) (by unfold Rainbow; decide)) h2200
  have h0000 := get0 (hf.A 0 0 0) h1000 h2000
  have h1112 := get1 (hf.C' 1 1 2)
    (hf.vanish (1,1,0,2) (by unfold Rainbow; decide)) h1122
  have h1111 := get1 (hf.D 1 1 1) h1110 h1112
  obtain ⟨a,b,c,d⟩ := x
  apply extend_line (fun t => f (t,b,c,d)) (hf.A b c d) _ _ a
  all_goals apply extend_line (fun t => f (_,t,c,d)) (hf.B _ c d) _ _ b
  all_goals apply extend_line (fun t => f (_,_,t,d)) (hf.C' _ _ d) _ _ c
  all_goals apply extend_line (fun t => f (_,_,_,t)) (hf.D _ _ _) _ _ d
  all_goals assumption

def combine (w : C → R) (x : Q) := ∑ i, w i * power i x

theorem combine_good (w : C → R) : Good (combine w) :=
  Good.sum Finset.univ (f := fun i x => w i * power i x)
    (fun i => (power_good i).smul (w i))

theorem combine_probe (w : C → R) (j : C) : combine w (probe j) = w j := by
  simp [combine, isolate]

theorem expand {f : Q → R} (hf : Good f) :
    f = combine (fun i => f (probe i)) := by
  funext x
  apply sub_eq_zero.mp
  exact (hf.sub (combine_good _)).zero (by intro i; simp [combine_probe]) x

theorem box_span (f : Q → R) : Good f ↔ ∃! w : C → R, f = combine w := by
  constructor
  · intro hf
    refine ⟨fun i => f (probe i), expand hf, ?_⟩
    intro w he
    funext i
    rw [he, combine_probe]
  · rintro ⟨w, rfl, _⟩
    exact combine_good w

#print axioms isolate
#print axioms power_good
#print axioms Good.smul
#print axioms Good.sum
#print axioms Good.sub
#print axioms Good.zero
#print axioms combine_good
#print axioms combine_probe
#print axioms expand
#print axioms box_span
end LRBox
