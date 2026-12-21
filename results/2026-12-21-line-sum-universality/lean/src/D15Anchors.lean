import D15Packing

namespace GQ
variable {q : ℕ} {G : Type} [AddCommGroup G]

/-- Extend the anchor values to the whole array by using the last symbol
on each axis for the negative sum of its other symbols. -/
def anchorExtend : (d : ℕ) → (Grid q (Fin d) → G) → Grid (q+1) (Fin d) → G
  | 0, f => fun _ => f (fun i => Fin.elim0 i)
  | d+1, f => packTable (fun t => anchorExtend d (fun x => f (Fin.cons t x)))

def anchorRead {d : ℕ} (g : Grid (q+1) (Fin d) → G) : Grid q (Fin d) → G :=
  fun x => g (fun i => (x i).castSucc)

theorem anchorExtend_lines (d : ℕ) (f : Grid q (Fin d) → G) : Lines (anchorExtend d f) := by
  induction d with
  | zero => intro i; exact Fin.elim0 i
  | succ d ih => exact packTable_lines _ (fun t => ih _)

theorem anchorRead_extend (d : ℕ) (f : Grid q (Fin d) → G) :
    anchorRead (anchorExtend d f) = f := by
  induction d with
  | zero =>
    funext x
    change f (fun i => Fin.elim0 i) = f x
    congr
    funext i; exact Fin.elim0 i
  | succ d ih =>
    funext x
    obtain ⟨a,y,rfl⟩ : ∃ (a : Fin q) (y : Grid q (Fin d)), Fin.cons a y = x := ⟨x 0,Fin.tail x,Fin.cons_self_tail x⟩
    have he : (fun i : Fin (d+1) => Fin.castSucc (Fin.cons (α := fun _ => Fin q) a y i)) = Fin.cons a.castSucc (fun i => (y i).castSucc) := by
      funext i; refine Fin.cases rfl (fun j => rfl) i
    change packTable (fun t => anchorExtend d (fun z => f (Fin.cons t z))) _ = _
    rw [he,packTable_anchor]
    exact congrFun (ih (fun z => f (Fin.cons a z))) y

theorem anchorExtend_read (d : ℕ) (g : Grid (q+1) (Fin d) → G) (hl : Lines g) :
    anchorExtend d (anchorRead g) = g := by
  induction d with
  | zero =>
    funext x
    change g (fun i => (Fin.elim0 i : Fin q).castSucc) = g x
    congr
    funext i; exact Fin.elim0 i
  | succ d ih =>
    let M : Fin q → Grid (q+1) (Fin d) → ℤ := fun _ _ => 1
    have hs : Q4.Supported (packMask M) g := by
      intro x hx
      obtain ⟨a,y,rfl⟩ : ∃ (a : Fin (q+1)) (y : Grid (q+1) (Fin d)), Fin.cons a y = x := ⟨x 0,Fin.tail x,Fin.cons_self_tail x⟩
      revert hx
      refine Fin.lastCases ?_ (fun t => ?_) a <;> simp [M]
    obtain ⟨ha,hg⟩ := packTable_inverse M g hl hs
    change packTable (fun t => anchorExtend d (fun z => anchorRead g (Fin.cons t z))) = g
    apply Eq.trans _ hg.symm
    congr 1
    funext t
    have a : (fun z => anchorRead (fun y => g (Fin.cons t.castSucc y)) z) =
        (fun z => anchorRead g (Fin.cons t z)) := by
      funext z
      unfold anchorRead
      apply congrArg g
      funext i
      refine Fin.cases rfl (fun j => rfl) i
    rw [← a]
    exact ih _ (ha t).1

def anchorEquiv (d : ℕ) (G : Type) [AddCommGroup G] :
    (Grid q (Fin d) → G) ≃ {g : Grid (q+1) (Fin d) → G // Lines g} where
  toFun f := ⟨anchorExtend d f,anchorExtend_lines d f⟩
  invFun g := anchorRead g.val
  left_inv f := anchorRead_extend d f
  right_inv g := Subtype.ext (anchorExtend_read d g.val g.property)

#print axioms anchorEquiv
end GQ
