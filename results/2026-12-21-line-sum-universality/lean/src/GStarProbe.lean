import GStarGate
namespace GQ.Star
variable {q : ℕ} (a b c d : Fin q)

def cross (a b p t : Fin q) : Prop := p ≠ t ∧ ((p = a ∨ p = b) ↔ ¬(t = a ∨ t = b))

def privateProbe (a b c j i z u v r s t w : Fin q) (negative : Bool) : Prop :=
  (cross a b i r ∧ cross a b z s ∧ cross a b u t ∧ cross a c v w) ∧
  (∀ {R : Type} [AddCommGroup R] (f : Fin q → R),
     gate a b f i z u v = if negative then -f j else f j) ∧
  (∀ {R : Type} [AddCommGroup R] (f : Fin q → R) (I Z U V : Fin q),
    (I = i ∨ I = r) → (Z = z ∨ Z = s) → (U = u ∨ U = t) → (V = v ∨ V = w) →
      (I = i ∧ Z = z ∧ U = u ∧ V = v) ∨ gate a b f I Z U V = 0)

set_option maxHeartbeats 1000000 in
theorem probe_zero (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    privateProbe a b c a a a a a c c d d false := by
  refine ⟨?_,?_,?_⟩
  · simp_all [cross,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd]
  · intro R inst f
    simp [gate,stage,lift,ab]
  · intro R inst f i z u v hi hz hu hv
    rcases hi with h1|h1 <;> rcases hz with h2|h2 <;> rcases hu with h3|h3 <;>
      rcases hv with h4|h4 <;> simp_all [gate,stage,lift,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd]

set_option maxHeartbeats 1000000 in
theorem probe_one (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    privateProbe a b c b b b b b d c d c true := by
  refine ⟨?_,?_,?_⟩
  · simp_all [cross,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd]
  · intro R inst f
    simp [gate,stage,lift,Ne.symm ab]
  · intro R inst f i z u v hi hz hu hv
    rcases hi with h1|h1 <;> rcases hz with h2|h2 <;> rcases hu with h3|h3 <;>
      rcases hv with h4|h4 <;> simp_all [gate,stage,lift,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd]

set_option maxHeartbeats 1000000 in
theorem probe_more (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    privateProbe a b c c c c b c b a d d false ∧
    privateProbe a b c d d d b d b a c c false := by
  constructor <;> refine ⟨?_,?_,?_⟩
  all_goals first
    | solve | simp_all [cross,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd]
    | solve | intro R inst f; simp_all [gate,stage,lift,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd]
    | intro R inst f i z u v hi hz hu hv
      rcases hi with h1|h1 <;> rcases hz with h2|h2 <;> rcases hu with h3|h3 <;>
        rcases hv with h4|h4 <;> simp_all [gate,stage,lift,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd]
end GQ.Star
