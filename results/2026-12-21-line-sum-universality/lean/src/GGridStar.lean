import GBox4
namespace GQ.Star
variable {q : ℕ} {R : Type*}

def asGrid (f : Fin q → Fin q → Fin q → Fin q → R) (x : Grid q (Fin 4)) : R :=
  f (x 0) (x 1) (x 2) (x 3)

def asCurried (g : Grid q (Fin 4) → R) (i z u v : Fin q) : R := g ![i,z,u,v]

theorem tuple_eq (x : Grid q (Fin 4)) : ![x 0,x 1,x 2,x 3] = x := by
  funext i; fin_cases i <;> rfl

@[simp] theorem grid_curried (g : Grid q (Fin 4) → R) : asGrid (asCurried g) = g := by
  funext x; exact congrArg g (tuple_eq x)

@[simp] theorem curried_grid (f : Fin q → Fin q → Fin q → Fin q → R) : asCurried (asGrid f) = f := by
  funext i z u v; rfl

theorem lines4_iff [AddCommGroup R] (f : Fin q → Fin q → Fin q → Fin q → R) :
    Lines4 f ↔ Lines (asGrid f) := by
  constructor
  · intro h j x
    fin_cases j
    · simpa [asGrid] using h.1 (x 1) (x 2) (x 3)
    · simpa [asGrid] using h.2.1 (x 0) (x 2) (x 3)
    · simpa [asGrid] using h.2.2.1 (x 0) (x 1) (x 3)
    · simpa [asGrid] using h.2.2.2 (x 0) (x 1) (x 2)
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro z u v; have e := h 0 ![z,z,u,v]; simpa [asGrid] using e
    · intro i u v; have e := h 1 ![i,i,u,v]; simpa [asGrid] using e
    · intro i z v; have e := h 2 ![i,z,i,v]; simpa [asGrid] using e
    · intro i z u; have e := h 3 ![i,z,u,i]; simpa [asGrid] using e
end GQ.Star
