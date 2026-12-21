import GCore

namespace GQ

variable {q d : ℕ} {m H : ℤ} {R : Type*} [CommRing R]

def padAxis (f : Grid (q+2) (Fin d) → R) (x : Grid (q+2) (Fin (d+1))) : R :=
  Fin.cases (f (Fin.tail x)) (Fin.cases (-f (Fin.tail x)) (fun _ => 0)) (x 0)

theorem padAxis_cons (f : Grid (q+2) (Fin d) → R) (a : Fin (q+2)) (x : Grid (q+2) (Fin d)) :
    padAxis f (Fin.cons a x) = Fin.cases (f x) (Fin.cases (-f x) (fun _ => 0)) a := by
  simp only [padAxis, Fin.cons_zero, Fin.tail_cons]

theorem padAxis_lines {f : Grid (q+2) (Fin d) → R} (h : Lines f) : Lines (padAxis f) := by
  intro i y
  obtain ⟨a,x,rfl⟩ : ∃ (a : Fin (q+2)) (x : Grid (q+2) (Fin d)), Fin.cons a x = y :=
    ⟨y 0, Fin.tail y, Fin.cons_self_tail y⟩
  cases i using Fin.cases with
  | zero => simp [Fin.update_cons_zero, padAxis_cons,Fin.sum_univ_succ]
  | succ j =>
    simp only [← Fin.cons_update, padAxis_cons]
    refine Fin.cases ?_ (fun b => Fin.cases ?_ (fun c => ?_) b) a <;>
      simp only [Fin.cases_zero,Fin.cases_succ,Finset.sum_neg_distrib,h j x, neg_zero, Finset.sum_const_zero]

theorem padAxis_circuit {f : Grid (q+2) (Fin d) → ℚ} (h : Circuit f) : Circuit (padAxis f) := by
  refine ⟨padAxis_lines h.1, ?_, ?_⟩
  · intro he
    apply h.2.1
    funext x
    simpa [padAxis_cons] using congrFun he (Fin.cons 0 x)
  intro g hg hs
  have hl : Lines (fun x : Grid (q+2) (Fin d) => g (Fin.cons 0 x)) := by
    intro i x
    simpa only [← Fin.cons_update] using hg i.succ (Fin.cons 0 x)
  obtain ⟨k,hk⟩ := h.2.2 _ hl (by
    intro x hx
    apply hs
    simp [padAxis_cons, hx])
  refine ⟨k, fun y => ?_⟩
  obtain ⟨a,x,rfl⟩ : ∃ (a : Fin (q+2)) (x : Grid (q+2) (Fin d)), Fin.cons a x = y :=
    ⟨y 0, Fin.tail y, Fin.cons_self_tail y⟩
  have ho (t : Fin q) : g (Fin.cons t.succ.succ x) = 0 := hs _ (by simp [padAxis_cons])
  have h1 := hg 0 (Fin.cons 0 x)
  simp only [Fin.update_cons_zero, Fin.sum_univ_succ, ho, Finset.sum_const_zero, add_zero] at h1
  have hneg := eq_neg_of_add_eq_zero_right h1
  refine Fin.cases ?_ (fun b => Fin.cases ?_ (fun c => ?_) b) a <;>
    simp only [padAxis_cons,Fin.cases_zero,Fin.cases_succ,hneg,ho,hk,mul_neg,mul_zero]

theorem padAxis_profile {f : Grid (q+2) (Fin d) → ℤ} (h : Profile m H f) :
    Profile m H (padAxis f) := by
  obtain ⟨hl,hc,hp,⟨a,ha⟩,⟨b,hb⟩,hs⟩ := h
  refine ⟨padAxis_lines hl, ?_, ?_, ?_, ?_, ?_⟩
  · have he : (fun x => (↑(padAxis f x) : ℚ)) = padAxis (fun x => (f x : ℚ)) := by
      funext y
      obtain ⟨t,x,rfl⟩ : ∃ (t : Fin (q+2)) (x : Grid (q+2) (Fin d)), Fin.cons t x = y :=
        ⟨y 0, Fin.tail y, Fin.cons_self_tail y⟩
      refine Fin.cases ?_ (fun u => Fin.cases ?_ (fun v => ?_) u) t <;> simp only [padAxis_cons,Fin.cases_zero,Fin.cases_succ,Int.cast_neg,Int.cast_zero]
    rw [he]
    exact padAxis_circuit hc
  · intro r hr
    apply hp r
    intro x
    simpa [padAxis_cons] using hr (Fin.cons 0 x)
  · exact ⟨Fin.cons 0 a, by simpa [padAxis_cons] using ha⟩
  · exact ⟨Fin.cons 0 b, by simpa [padAxis_cons] using hb⟩
  · intro y
    obtain ⟨t,x,rfl⟩ : ∃ (t : Fin (q+2)) (x : Grid (q+2) (Fin d)), Fin.cons t x = y :=
      ⟨y 0, Fin.tail y, Fin.cons_self_tail y⟩
    refine Fin.cases ?_ (fun u => Fin.cases ?_ (fun v => ?_) u) t <;> simp only [padAxis_cons,Fin.cases_zero,Fin.cases_succ] <;> simp [hs x]

theorem pad_dimension (hq : 2 ≤ q) {f : Grid q (Fin d) → ℤ} (hf : Profile m H f)
    {D : ℕ} (hd : d ≤ D) : ∃ g : Grid q (Fin D) → ℤ, Profile m H g := by
  obtain ⟨k,rfl⟩ : ∃ k, q = k+2 := ⟨q-2,by omega⟩
  induction D, hd using Nat.le_induction with
  | base => exact ⟨f,hf⟩
  | succ _ _ ih =>
    obtain ⟨g,hg⟩ := ih
    exact ⟨padAxis g,padAxis_profile hg⟩

#print axioms pad_dimension
end GQ
