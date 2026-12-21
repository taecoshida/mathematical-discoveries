import D14Smith

/-! Removing the off-mask generators gives the literal column restriction. -/
noncomputable section
namespace GQ.Pres
open FreeAddCommGroup
variable {q : ℕ} {J G : Type} [DecidableEq J] [AddCommGroup G]
  (m : Grid q J → ℤ)

abbrev Cell := {x // m x ≠ 0}

def extendZero (z : Cell m → G) (x : Grid q J) : G :=
  if h : m x ≠ 0 then z ⟨x,h⟩ else 0

omit [DecidableEq J] in
@[simp] theorem extendZero_cell (z : Cell m → G) (x : Cell m) :
    extendZero m z x.val = z x := by simp [extendZero,x.property]

def maskRel (p : J × Grid q J) : FreeAddCommGroup (Cell m) :=
  ∑ t : Fin q, extendZero m of (Function.update p.2 p.1 t)

theorem sol_mask (z : Cell m → G) : Sol (maskRel m) z ↔ Lines (extendZero m z) := by
  have e (x : Grid q J) : lift z (extendZero m of x) = extendZero m z x := by
    by_cases h : m x = 0 <;> simp [extendZero,h]
  simp only [Sol,maskRel,Prod.forall,map_sum,e,Lines]

omit [DecidableEq J] in
theorem supported_ext (g : Grid q J → G) (hs : Q4.Supported m g) :
    extendZero m (g ∘ Subtype.val) = g := by
  funext x
  by_cases h : m x = 0
  · simp [extendZero,h,hs x h]
  · simp [extendZero,h]

theorem remove_zero :
    ∃ e : Presented (maskRel m) ≃+ Presented (gridRel m),
      ∀ x, e (gen _ x) = gen _ x.val := by
  apply equiv_of_read
  intro S _
  simp only [sol_grid,sol_mask]
  constructor
  · intro z
    constructor
    · intro hz
      exact ⟨extendZero m z, ⟨hz, fun x hx => by simp [extendZero,hx]⟩,
        funext (extendZero_cell m z)⟩
    · rintro ⟨g,⟨hl,hs⟩,rfl⟩
      rwa [supported_ext m _ hs]
  · rintro g w ⟨_,hs⟩ ⟨_,ht⟩ he
    exact (supported_ext m _ hs).symm.trans
      ((congrArg (extendZero m) he).trans (supported_ext m _ ht))

#print axioms remove_zero
end GQ.Pres
