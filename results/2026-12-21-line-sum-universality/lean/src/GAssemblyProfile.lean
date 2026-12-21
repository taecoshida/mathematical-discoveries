import GAssemblyUnique
import GAssembleProps
import GLift

namespace GQ
set_option synthInstance.maxSize 512
variable {q R V : ℕ} (T : Tile q) (row : Fin R → Fin q → Option (Fin V × Bool)) (w : Fin V → ℤ)

include T in
theorem Tile.asm_profile (hq : 4 ≤ q) (hl : RowLaws row w) (hp : Q4.Primitive w)
    (hk : ∀ z : Fin V → ℚ, RowLaws row z → ∃ k : ℚ, ∀ v, z v = k * (w v : ℚ))
    {m H : ℤ} (hm : ∃ v, |w v| = m) (hh : ∃ v, |w v| = H)
    (hb : ∀ v, m ≤ |w v| ∧ |w v| ≤ H) :
    ∃ f : Grid q (LiftAxes (Fin 4) (aRows q R) (aVars q R V)) → ℤ, Profile m H f := by
  obtain ⟨hlow,hatt⟩ := T.pack_mags row w
  refine ⟨_,liftW_profile hq (assembleRow row (T.sign row)) (T.pack row w)
    (T.pack_lines row w hl) (T.pack_laws row w) (T.pack_unique row w hk)
    (T.pack_prim row w hp) ?_ ?_ ?_⟩
  · obtain ⟨v,hv⟩ := hm
    obtain ⟨a,ha⟩ := hatt v
    exact ⟨a.1,a.2,ha.trans hv⟩
  · obtain ⟨v,hv⟩ := hh
    obtain ⟨a,ha⟩ := hatt v
    exact ⟨a.1,a.2,ha.trans hv⟩
  · intro v x
    rcases hlow (v,x) with h|⟨u,hu⟩
    · exact .inl h
    · change |T.pack row w v x| = |w u| at hu
      right
      rw [hu]; exact hb u

#print axioms Tile.asm_profile
end GQ
