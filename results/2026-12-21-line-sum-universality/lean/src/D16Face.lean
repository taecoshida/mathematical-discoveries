import D16FaceDefs
import GAssembledGrowth

namespace GQ
variable {q d : ℕ} {G H : Type} [AddCommGroup G] [AddCommGroup H]

private theorem sum_cons_grid (f : Grid q (Fin (d+1)) → G) :
    ∑ u, f u = ∑ t, ∑ v : Grid q (Fin d), f (Fin.cons t v) := by
  let e := Fin.consEquiv (n := d) (fun _ => Fin q)
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  rfl

private theorem faceSum_last (a : Grid q (Fin (d+1)) → G) (z : Grid (q+1) (Fin d)) :
    faceSum a (Fin.cons (Fin.last q) z) =
      ∑ t, faceSum (fun v : Grid q (Fin d) => a (Fin.cons t v)) z := by
  simp only [faceSum, faceAnchors, Finset.sum_filter]
  rw [sum_cons_grid]
  simp only [Fin.forall_fin_succ (n := d), Fin.cons_zero, Fin.cons_succ, true_or, true_and]
  apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; split_ifs <;> rfl

private theorem faceSum_fst (a : Grid q (Fin (d+1)) → G) (z : Grid (q+1) (Fin d)) (t : Fin q) :
    faceSum a (Fin.cons t.castSucc z) =
      faceSum (fun v : Grid q (Fin d) => a (Fin.cons t v)) z := by
  simp only [faceSum, faceAnchors, Finset.sum_filter]
  rw [sum_cons_grid, Finset.sum_eq_single t]
  · simp only [Fin.forall_fin_succ (n := d), Fin.cons_zero, Fin.cons_succ, or_true, true_and]
    apply Finset.sum_congr rfl; intro y _; split_ifs <;> rfl
  · intro b _ h
    simp [Fin.forall_fin_succ (n := d), Ne.symm h]
  · simp

theorem anchorExtend_faceSum (d : ℕ) (a : Grid q (Fin d) → G) (z : Grid (q+1) (Fin d)) :
    anchorExtend d a z = ((-1 : ℤ) ^ starCount z) • faceSum a z := by
  induction d with
  | zero =>
    simp [anchorExtend, starCount, faceSum, faceAnchors, Grid]
    exact congrArg a (Subsingleton.elim _ _)
  | succ d ih =>
    obtain ⟨b,y,rfl⟩ : ∃ b y, Fin.cons b y = z := ⟨z 0, Fin.tail z, Fin.cons_self_tail z⟩
    refine Fin.lastCases ?_ (fun t => ?_) b
    · have hs : starCount (Fin.cons (Fin.last q) y) = 1 + starCount y := by
        unfold starCount; rw [Fin.sum_univ_succ]; simp
      simp only [anchorExtend, packTable_last, ih, hs, faceSum_last, Finset.sum_zsmul,
        pow_add, pow_one, mul_smul, neg_one_smul]
    · have hs : starCount (Fin.cons t.castSucc y) = starCount y := by
        unfold starCount; rw [Fin.sum_univ_succ]; simp
      simp only [anchorExtend, packTable_anchor, ih, hs, faceSum_fst]

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem faceExtend_reindex (e : I ≃ J) (a : Grid q I → G) (z : Grid (q+1) J) :
    faceExtend (fun u : Grid q J => a (u ∘ e)) z = faceExtend a (z ∘ e) := by
  unfold faceExtend
  have hs : starCount z = starCount (z ∘ e) :=
    (Equiv.sum_comp e (fun j => if z j = Fin.last q then 1 else 0 : J → ℕ)).symm
  rw [hs]
  congr 1
  simp only [faceSum, faceAnchors, Finset.sum_filter]
  apply Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl (Fin q)))
  intro u
  change (if ∀ j, z j = Fin.last q ∨ z j = (u j).castSucc then a (u ∘ e) else 0) =
    (if ∀ i, z (e i) = Fin.last q ∨ z (e i) = (u (e i)).castSucc then a (u ∘ e) else 0)
  have he : (∀ j, z j = Fin.last q ∨ z j = (u j).castSucc) ↔
      ∀ i, z (e i) = Fin.last q ∨ z (e i) = (u (e i)).castSucc :=
    ⟨fun h i => h (e i), fun h j => by simpa using h (e.symm j)⟩
  exact if_congr he rfl rfl

theorem faceExtend_lines (a : Grid q I → G) : Lines (faceExtend a) := by
  let e := Fintype.equivFin I
  have h := Rec.lines_reindex e.symm (anchorExtend_lines _ (fun u => a (u ∘ e)))
  have he : (fun z : Grid (q+1) I => anchorExtend _ (fun u => a (u ∘ e)) (z ∘ e.symm)) =
      faceExtend a := by
    funext z
    rw [anchorExtend_faceSum]
    simpa [faceExtend, Function.comp_def] using faceExtend_reindex e a (z ∘ e.symm)
  exact he ▸ h

def faceRead (g : Grid (q+1) I → G) (u : Grid q I) : G :=
  g (fun i => (u i).castSucc)

theorem faceRead_extend (a : Grid q I → G) : faceRead (faceExtend a) = a := by
  funext u
  have he : faceAnchors (fun i => (u i).castSucc) = {u} := by
    ext v
    simp [← funext_iff, eq_comm]
  simp [faceRead, faceExtend, starCount, faceSum, he]

theorem faceExtend_read (g : Grid (q+1) I → G) (hl : Lines g) :
    faceExtend (faceRead g) = g := by
  let e := Fintype.equivFin I
  funext z
  have h := congrFun (anchorExtend_read _ _ (Rec.lines_reindex e hl)) (z ∘ e.symm)
  rw [anchorExtend_faceSum] at h
  have he := faceExtend_reindex e (faceRead g) (z ∘ e.symm)
  change faceExtend (fun u => faceRead g (u ∘ e)) (z ∘ e.symm) = g ((z ∘ e.symm) ∘ e) at h
  rw [he] at h
  simpa [Function.comp_def] using h

theorem faceExtend_natural (φ : G →+ H) (a : Grid q I → G) (z : Grid (q+1) I) :
    φ (faceExtend a z) = faceExtend (φ ∘ a) z := by
  simp [faceExtend, faceSum, map_zsmul, map_sum]

theorem faceExtend_supported (M : Grid (q+1) I → ℤ) (a : Grid q I → G) :
    Q4.Supported M (faceExtend a) ↔ MissingFaces M a := by
  have hn (n : ℕ) (b : G) : ((-1 : ℤ) ^ n) • b = 0 ↔ b = 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, neg_one_smul, neg_eq_zero, ih]
  simp only [Q4.Supported, MissingFaces, faceExtend, hn]

def maskedFaceEquiv (M : Grid (q+1) I → ℤ) (G : Type) [AddCommGroup G] :
    {a : Grid q I → G // MissingFaces M a} ≃
      {g : Grid (q+1) I → G // Lines g ∧ Q4.Supported M g} where
  toFun a := ⟨faceExtend a.val, faceExtend_lines _, (faceExtend_supported M _).mpr a.property⟩
  invFun g := ⟨faceRead g.val, (faceExtend_supported M _).mp (by
    rw [faceExtend_read _ g.property.1]; exact g.property.2)⟩
  left_inv a := Subtype.ext (faceRead_extend a.val)
  right_inv g := Subtype.ext (faceExtend_read g.val g.property.1)

theorem anchorExtend_natural (φ : G →+ H) (d : ℕ) (a : Grid q (Fin d) → G)
    (z : Grid (q+1) (Fin d)) :
    φ (anchorExtend d a z) = anchorExtend d (φ ∘ a) z := by
  rw [anchorExtend_faceSum, anchorExtend_faceSum]
  exact faceExtend_natural φ a z

theorem MissingFaces.map {M : Grid (q+1) I → ℤ} {a : Grid q I → G}
    (h : MissingFaces M a) (φ : G →+ H) : MissingFaces M (φ ∘ a) := by
  intro z hz
  have he := congrArg φ (h z hz)
  simpa [faceSum, map_sum] using he

theorem maskedFaceEquiv_natural (M : Grid (q+1) I → ℤ) (φ : G →+ H)
    (a : {a : Grid q I → G // MissingFaces M a}) :
    φ ∘ (maskedFaceEquiv M G a).val =
      (maskedFaceEquiv M H ⟨φ ∘ a.val, a.property.map φ⟩).val :=
  funext (faceExtend_natural φ a.val)

#print axioms anchorExtend_faceSum
#print axioms maskedFaceEquiv
#print axioms maskedFaceEquiv_natural
end GQ
