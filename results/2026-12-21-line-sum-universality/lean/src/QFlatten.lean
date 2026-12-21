import QConcreteDefs
import QDimensions
import QRecurrence
import Mathlib.Data.Fintype.EquivFin
namespace Q4
variable {I J Y S : Type*} [DecidableEq I] [DecidableEq J]

theorem grid_update (e : I ≃ J) (x : Grid J) (j : J) (a : Fin 4) :
    Function.update x j a ∘ e = Function.update (x ∘ e) (e.symm j) a := by
  funext i
  by_cases hi : i = e.symm j
  · subst i; simp
  · have hij : e i ≠ j := fun he => hi (e.eq_symm_apply.mpr he)
    simp [Function.update_of_ne hi, Function.update_of_ne hij]

theorem lines_reindex [AddMonoid S] (e : I ≃ J) {f : Grid I → S} (h : Lines f) :
    Lines (fun x : Grid J => f (x ∘ e)) := by
  intro j x
  simp only [grid_update]
  exact h (e.symm j) (x ∘ e)

theorem circuit_reindex (e : I ≃ J) {f : Grid I → ℚ} (h : Circuit f) :
    Circuit (fun x : Grid J => f (x ∘ e)) := by
  refine ⟨lines_reindex e h.1, ?_, ?_⟩
  · intro hz
    apply h.2.1
    funext y
    simpa [Function.comp_def] using congrFun hz (y ∘ e.symm)
  · intro g hg hs
    obtain ⟨k,hk⟩ := h.2.2 _ (lines_reindex e.symm hg) (by
      intro y hy
      exact hs (y ∘ e.symm) (by simpa [Function.comp_def] using hy))
    refine ⟨k, fun x => ?_⟩
    simpa [Function.comp_def] using hk (x ∘ e)

omit [DecidableEq I] [DecidableEq J] in
theorem primitive_reindex (e : I ≃ J) {f : Grid I → ℤ} (h : Primitive f) :
    Primitive (fun x : Grid J => f (x ∘ e)) := by
  intro d hd
  apply h d
  intro y
  simpa [Function.comp_def] using hd (y ∘ e.symm)

omit [DecidableEq I] [DecidableEq J] in
theorem magnitudes_reindex (e : I ≃ J) {f : Grid I → ℤ} {w : Y → ℤ} (h : Magnitudes f w) :
    Magnitudes (fun x : Grid J => f (x ∘ e)) w := by
  refine ⟨fun x => h.1 _, fun y => ?_⟩
  obtain ⟨x,hx⟩ := h.2 y
  exact ⟨x ∘ e.symm, by simpa [Function.comp_def] using hx⟩

theorem axes_card (R V : ℕ) :
    Fintype.card (Option (CAxes R V)) = 11 + Nat.clog 2 R + Nat.clog 2 V := by
  unfold CAxes
  rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, addr_card]
  omega

theorem realization_flatten {R V : ℕ} {w : Fin V → ℤ} {f : Grid (Option (CAxes R V)) → ℤ}
    (hf : Lines f ∧ Circuit (fun x => (f x : ℚ)) ∧ Primitive f ∧ Magnitudes f w) :
    ∃ g : Grid (Fin (11 + Nat.clog 2 R + Nat.clog 2 V)) → ℤ,
      Lines g ∧ Circuit (fun x => (g x : ℚ)) ∧ Primitive g ∧ Magnitudes g w := by
  let e := Fintype.equivFinOfCardEq (axes_card R V)
  exact ⟨fun x => f (x ∘ e), lines_reindex e hf.1, circuit_reindex e hf.2.1,
    primitive_reindex e hf.2.2.1, magnitudes_reindex e hf.2.2.2⟩

theorem profile_of_realization {m H : ℤ} {w : Y → ℤ} {f : Grid I → ℤ}
    (hf : Lines f ∧ Circuit (fun x => (f x : ℚ)) ∧ Primitive f ∧ Magnitudes f w)
    (hmin : ∃ y, |w y| = m) (hmax : ∃ y, |w y| = H)
    (hb : ∀ y, m ≤ |w y| ∧ |w y| ≤ H) : Profile m H f := by
  obtain ⟨hl,hc,hp,hm⟩ := hf
  refine ⟨hl,hc,hp,?_,?_,?_⟩
  · obtain ⟨y,hy⟩ := hmin
    obtain ⟨x,hx⟩ := hm.2 y
    exact ⟨x,hx.trans hy⟩
  · obtain ⟨y,hy⟩ := hmax
    obtain ⟨x,hx⟩ := hm.2 y
    exact ⟨x,hx.trans hy⟩
  · intro x
    rcases hm.1 x with hz | ⟨y,hy⟩
    · exact Or.inl hz
    · exact Or.inr (hy ▸ hb y)

#print axioms lines_reindex
#print axioms circuit_reindex
#print axioms primitive_reindex
#print axioms magnitudes_reindex
#print axioms axes_card
#print axioms realization_flatten
#print axioms profile_of_realization
end Q4
