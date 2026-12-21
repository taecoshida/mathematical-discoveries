import GPad
import GRecurrence
import GExtremal

namespace GQ.Rec
open Asymptotics Filter
open Q4 (binaryLog)

/-- Explicit remaining hypothesis. It asks for a grid realization of arbitrary
signed q-term systems with a primitive, nowhere zero, one-dimensional kernel. -/
def Realizes (q C : ℕ) : Prop :=
  ∀ {R V : ℕ}, 0 < R → 0 < V →
  ∀ (a : Fin R → Fin q → Option (Fin V × Bool)) (y : Fin V → ℤ),
    RowLaws a y → (∀ i, y i ≠ 0) → Q4.Primitive y →
    (∀ z : Fin V → ℚ, RowLaws a z → ∃ k : ℚ, ∀ i, z i = k * (y i : ℚ)) →
    ∃ f : Grid q (Fin (C + Nat.clog 2 R + Nat.clog 2 V)) → ℤ,
      Lines f ∧ Circuit (fun x => (f x : ℚ)) ∧ Q4.Primitive f ∧ Q4.Magnitudes f y

variable {q C : ℕ}

theorem profile_of_realizes (hq : 4 ≤ q) (hr : Realizes q C) (n : ℕ) :
    ∃ f : Grid q (Fin (C + Nat.clog 2 (n+1) + Nat.clog 2 (n+2))) → ℤ,
      Profile ((r q : ℤ)*2^n) (((r q : ℤ)+1)*2^n) f := by
  obtain ⟨f,hl,hc,hp,hm,ha⟩ := hr (by omega : 0 < n+1) (by omega : 0 < n+2)
    (row q n) (w q n) (laws hq n) (fun i => (positive hq i).ne') (primitive q n) (ker hq)
  obtain ⟨i,hi⟩ := min_attained hq n
  obtain ⟨j,hj⟩ := max_attained hq n
  obtain ⟨x,hx⟩ := ha i
  obtain ⟨y,hy⟩ := ha j
  refine ⟨f,hl,hc,hp,⟨x,hx.trans hi⟩,⟨y,hy.trans hj⟩,fun z => ?_⟩
  rcases hm z with h|⟨l,h⟩
  · exact .inl h
  · right
    rw [h]
    exact abs_bounds hq l

theorem critical_dimension (C k : ℕ) :
    C + Nat.clog 2 (2^k-1+1) + Nat.clog 2 (2^k-1+2) = C+1+2*k := by
  have hk : 1 ≤ (2 : ℕ)^k := Nat.one_le_pow _ _ (by decide)
  have h := Q4.power_dimension k
  rw [show 2^k-1+2 = (2 : ℕ)^k+1 by omega, Nat.sub_add_cancel hk]
  omega

def critical (q : ℕ) (m H : ℤ) : Prop := (r q : ℤ)*H = ((r q : ℤ)+1)*m

theorem attains_of_realizes (hq : 4 ≤ q) (hr : Realizes q C) (D : ℕ) (hd : C+1 ≤ D) :
    Attains q (critical q) D ((r q+1)*2^(2^((D-(C+1))/2)-1 : ℕ)) := by
  let k := (D-(C+1))/2
  let n := 2^k-1
  obtain ⟨f,hf⟩ := profile_of_realizes hq hr n
  have hdim : C + Nat.clog 2 (n+1) + Nat.clog 2 (n+2) ≤ D := by
    unfold n
    rw [critical_dimension]
    unfold k
    omega
  obtain ⟨g,hg⟩ := pad_dimension (by omega) hf hdim
  refine ⟨(r q : ℤ)*2^n,g,mul_pos (r_pos hq) (pow_pos (by decide) _),?_,?_⟩
  · unfold critical
    push_cast
    change (r q : ℤ)*(((r q : ℤ)+1)*2^n) = ((r q : ℤ)+1)*((r q : ℤ)*2^n)
    ring
  · push_cast
    exact hg

theorem lower_of_realizes (hq : 4 ≤ q) (hr : Realizes q C) (D : ℕ) (hd : C+1 ≤ D) :
    2^(2^((D-(C+1))/2) : ℕ) ≤ maxHeight q (critical q) D := by
  refine le_trans ?_ ((attains_of_realizes hq hr D hd).le_max (by omega))
  have h : 1 ≤ (2 : ℕ)^((D-(C+1))/2) := Nat.one_le_pow _ _ (by decide)
  have hp : 2 ≤ r q+1 := by unfold r; omega
  refine le_trans ?_ (Nat.mul_le_mul_right _ hp)
  rw [← pow_succ', Nat.sub_add_cancel h]

theorem theta_of_realizes (hq : 4 ≤ q) (hr : Realizes q C) :
    (fun D : ℕ => binaryLog (binaryLog (maxHeight q (critical q) D))) =Θ[atTop]
      (fun D : ℕ => (D : ℝ)) :=
  theta_of_lower (N := C+1) (lower_of_realizes hq hr)

#print axioms profile_of_realizes
#print axioms critical_dimension
#print axioms attains_of_realizes
#print axioms lower_of_realizes
#print axioms theta_of_realizes
end GQ.Rec
