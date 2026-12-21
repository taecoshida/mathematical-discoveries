import GPackDefs

namespace GQ.FullTile
open Q4.Iso
variable {q R V : ℕ} (T : FullTile q) (row : Fin R → Fin q → Option (Fin V × Bool))
  {S : Type} [CommRing S] (y : Fin V → S)

theorem packG_laws (x : Cell q) :
    Q4.RowLaws (assembleRow row (T.sign row)) (fun v => T.packG row y v x) := by
  rw [T.pack_law_iff]
  intro e
  simp only [packG,aPack_A,aPack_B,aPack_C,aPack_D,aPack_E,sbG,vbG]
  cases hr : row e.1 e.2 with
  | none => simp [rowEval,hr]
  | some p =>
    obtain ⟨v,b⟩ := p
    cases b <;> simp [rowEval,hr,mul_assoc]

private theorem scaled {f : Cell q → ℤ} (c : S) (h : Lines f) :
    Lines (fun x => c * (f x : S)) := by
  intro i x
  rw [← Finset.mul_sum, ← Int.cast_sum, h i x, Int.cast_zero, mul_zero]

private theorem diff {f g : Cell q → S} (h : Lines f) (k : Lines g) :
    Lines (fun x => f x - g x) := by
  intro i x
  rw [Finset.sum_sub_distrib, h i x, k i x, sub_self]

theorem packG_lines (hl : RowLaws row y) : ∀ i, Lines (T.packG row y i) := by
  have ha (r) : Lines (T.raG row y r) := T.agen_lines S _ (hl r)
  have hb (v) : Lines (T.vbG y v) := scaled _ T.bl
  have hc (e) : Lines (T.wcG row y e) := scaled _ (T.cl _)
  have hs (e) : Lines (T.sbG row y e) := scaled _ T.bl
  apply aCases <;> intro i <;> simp only [packG,aPack_A,aPack_B,aPack_C,aPack_D,aPack_E]
  · exact ha i
  · exact hb i
  · exact hc i
  · exact diff (ha _) (hc _)
  · exact diff (hs _) (hc _)

private theorem slot_rowG (r : Fin R) (j : Fin q) :
    Slot (V := V) (fun _ _ y => rowEval (row r) y j) := by
  cases he : row r j with
  | none => left; intros; simp [rowEval,he]
  | some p =>
    obtain ⟨v,b⟩ := p
    right; refine ⟨v,?_⟩
    cases b
    · right; intros; simp [rowEval,he]
    · left; intros; simp [rowEval,he]

private theorem slot_left {f : Fam V} (h : Slot f) (a : ℤ) (ha : |a| = 1) :
    Slot (fun S _ y => (a : S) * f S y) := by
  simpa only [mul_comm] using h.mul a (.inr ha)

theorem packG_slot (i : Fin (aVars q R V)) (x : Cell q) :
    Slot (V := V) (fun _ _ y => T.packG row y i x) := by
  have ha (r) : Slot (V := V) (fun _ _ y => T.raG row y r x) := by
    rcases T.agen_slot x with h|⟨j,e,he,h⟩
    · left; intros; simp [raG,h]
    · simpa only [raG,h] using slot_left (slot_rowG row r j) e he
  have hb (v) : Slot (V := V) (fun _ _ y => T.vbG y v x) :=
    Slot.mul (f := fun _ _ y => y v) (.inr ⟨v,.inl (by intros; rfl)⟩) _ (T.bv x)
  have hc (e) : Slot (V := V) (fun _ _ y => T.wcG row y e x) :=
    (slot_left (slot_rowG row e.1 e.2) _ (T.sv e.2)).mul _ (T.cv e.2 x)
  have hs (e) : Slot (V := V) (fun _ _ y => T.sbG row y e x) := by
    simpa only [sbG,Int.cast_mul] using
      (slot_left (slot_rowG row e.1 e.2) (T.s e.2 * T.u e.2)
        (by rw [abs_mul,T.sv,T.uv,one_mul])).mul _ (T.bv x)
  induction i using aCases <;> simp only [packG,aPack_A,aPack_B,aPack_C,aPack_D,aPack_E]
  · exact ha _
  · exact hb _
  · exact hc _
  · rename_i e
    apply slot_sub (ha _) (hc _)
    intro w h1 h2
    simp only [raG,T.aint] at h1
    have ex := T.ac _ e.2 x h1 (fun h => h2 (by simp [wcG,h]))
    simpa only [ex,packG,aPack_D,sub_eq_zero] using
      (show T.packG row w (aD V e) x = 0 by rw [packG_int,ex,T.pack_p])
  · rename_i e
    apply slot_sub (hs _) (hc _)
    intro w h1 h2
    have ex := T.bc e.2 x (fun h => h1 (by simp [sbG,h])) (fun h => h2 (by simp [wcG,h]))
    simpa only [ex,packG,aPack_E,sub_eq_zero] using
      (show T.packG row w (aE V e) x = 0 by rw [packG_int,ex,T.pack_t])

theorem packG_supported (i : Fin (aVars q R V)) :
    Q4.Supported (T.toTile.pack row (fun _ => 1) i) (T.packG row y i) := by
  rw [← packG_int]
  intro x hx
  exact (T.packG_slot row i x).zero hx S y

theorem packG_support_iff {U : Type} [CommRing U] (z : Fin V → U) :
    (∀ i, Q4.Supported (T.packG row y i) (T.packG row z i)) ↔ Q4.Supported y z := by
  constructor
  · intro h v hv
    simpa only [packG_probe] using h (aB q R v) T.base (by rw [packG_probe,hv])
  · intro h i x hx
    rcases T.packG_slot row i x with e|⟨v,e|e⟩
    · exact e U z
    · dsimp only at e; rw [e] at hx; rw [e,h v hx]
    · dsimp only at e; rw [e,neg_eq_zero] at hx; rw [e,h v hx,neg_zero]

#print axioms packG_slot
#print axioms packG_support_iff
#print axioms packG_lines
#print axioms packG_laws
end GQ.FullTile
