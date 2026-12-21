import GRecurrence
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Presentations by integer relations. A bijective readout on solutions in every
abelian group identifies the quotients, including torsion. -/
noncomputable section
namespace GQ.Pres
open FreeAddCommGroup
variable {I J V W G H : Type} [AddCommGroup G] [AddCommGroup H]
variable (A : I → FreeAddCommGroup V) (B : J → FreeAddCommGroup W)

def Sol (x : V → G) : Prop := ∀ i, lift x (A i) = 0

def relations := AddSubgroup.closure (Set.range A)
abbrev Presented := FreeAddCommGroup V ⧸ relations A

def gen (v : V) : Presented A := QuotientAddGroup.mk' (relations A) (of v)

theorem taut : Sol A (gen A) := by
  have e : lift (gen A) = QuotientAddGroup.mk' (relations A) :=
    lift_ext _ _ fun v => lift_apply_of _ v
  intro i
  rw [e]
  exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (Set.mem_range_self i))

def descend {x : V → G} (hx : Sol A x) : Presented A →+ G :=
  QuotientAddGroup.lift _ (lift x) ((AddSubgroup.closure_le _).2 (by
    rintro _ ⟨i,rfl⟩
    exact hx i))

@[simp] theorem descend_gen {x : V → G} (hx : Sol A x) (v : V) :
    descend A hx (gen A v) = x v := by
  unfold descend gen
  exact (QuotientAddGroup.lift_mk _ _ _).trans (lift_apply_of x v)

theorem post {x : V → G} (hx : Sol A x) (f : G →+ H) : Sol A (f ∘ x) := by
  have e : lift (f ∘ x) = f.comp (lift x) := lift_ext _ _ fun v => by simp
  intro i
  rw [e, AddMonoidHom.comp_apply, hx i, map_zero]

theorem gen_ext (f g : Presented A →+ G) (h : ∀ v, f (gen A v) = g (gen A v)) : f = g := by
  have e : f.comp (QuotientAddGroup.mk' (relations A)) =
      g.comp (QuotientAddGroup.mk' (relations A)) := lift_ext _ _ h
  exact AddMonoidHom.ext fun x => QuotientAddGroup.induction_on x fun z => DFunLike.congr_fun e z

theorem equiv_of_read (read : V → W)
    (h : ∀ (S : Type) [AddCommGroup S],
      (∀ x : V → S, Sol A x ↔ ∃ z, Sol B z ∧ z ∘ read = x) ∧
      ∀ z w : W → S, Sol B z → Sol B w → z ∘ read = w ∘ read → z = w) :
    ∃ e : Presented A ≃+ Presented B, ∀ v, e (gen A v) = gen B (read v) := by
  obtain ⟨z,hz,ez⟩ := ((h (Presented A)).1 _).1 (taut A)
  have ht := ((h (Presented B)).1 _).2 ⟨gen B, taut B, rfl⟩
  let f := descend A ht
  let g := descend B hz
  have hf (v : V) : f (gen A v) = gen B (read v) := descend_gen _ ht v
  have hg (w : W) : g (gen B w) = z w := descend_gen _ hz w
  have hi : g.comp f = AddMonoidHom.id _ := gen_ext A _ _ fun v => by
    rw [AddMonoidHom.comp_apply,hf,hg]
    exact congrFun ez v
  have hu : f ∘ z = gen B := (h (Presented B)).2 _ _ (post B hz f) (taut B) (by
    rw [Function.comp_assoc, ez]
    exact funext hf)
  have hj : f.comp g = AddMonoidHom.id _ := gen_ext B _ _ fun w => by
    rw [AddMonoidHom.comp_apply,hg]
    exact congrFun hu w
  exact ⟨{ toFun := f, invFun := g, left_inv := fun x => DFunLike.congr_fun hi x,
           right_inv := fun x => DFunLike.congr_fun hj x, map_add' := f.map_add }, hf⟩

variable {q : ℕ}

def matrixRel [Fintype V] (a : I → V → ℤ) (i : I) : FreeAddCommGroup V :=
  ∑ v, a i v • of v

@[simp] theorem sol_matrix [Fintype V] (a : I → V → ℤ) (x : V → G) :
    Sol (matrixRel a) x ↔ ∀ i, ∑ v, a i v • x v = 0 := by
  simp [Sol, matrixRel, map_sum]

def rowRel (row : I → Fin q → Option (V × Bool)) (i : I) : FreeAddCommGroup V :=
  ∑ j, rowEval (row i) of j

theorem row_map (row : Fin q → Option (V × Bool)) (x : V → G) (f : G →+ H) (j : Fin q) :
    f (rowEval row x j) = rowEval row (f ∘ x) j := by
  rcases h : row j with _|⟨v,b⟩
  · simp [rowEval,h]
  · cases b <;> simp [rowEval,h]

@[simp] theorem sol_row (row : I → Fin q → Option (V × Bool)) (x : V → G) :
    Sol (rowRel row) x ↔ RowLaws row x := by
  have e : (lift x) ∘ of = x := funext (lift_apply_of x)
  simp only [Sol, rowRel, map_sum, row_map, e, RowLaws]

variable [DecidableEq J] (m : Grid q J → ℤ)

def gridRel : (J × Grid q J) ⊕ {x // m x = 0} → FreeAddCommGroup (Grid q J)
  | .inl (j,x) => ∑ t : Fin q, of (Function.update x j t)
  | .inr x => of x.val

@[simp] theorem sol_grid (g : Grid q J → G) :
    Sol (gridRel m) g ↔ Lines g ∧ Q4.Supported m g := by
  simp [Sol, gridRel, Sum.forall, Prod.forall, Subtype.forall, Lines, Q4.Supported]

#print axioms equiv_of_read
end GQ.Pres
