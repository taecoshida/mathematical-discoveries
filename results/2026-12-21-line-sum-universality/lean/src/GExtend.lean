import GCore
import QMain

namespace GQ
open Function

variable {p q : ℕ} {I R : Type*} (h : p ≤ q)

def embedGrid (x : Grid p I) : Grid q I := Fin.castLE h ∘ x

theorem embed_inj : Injective (embedGrid (I := I) h) :=
  fun _ _ e => funext fun i => Fin.castLE_injective h (congrFun e i)

noncomputable def pad [Zero R] (f : Grid p I → R) : Grid q I → R :=
  extend (embedGrid h) f 0

@[simp] theorem pad_apply [Zero R] (f : Grid p I → R) (x : Grid p I) :
    pad h f (embedGrid h x) = f x := (embed_inj h).extend_apply f 0 x

theorem pad_off [Zero R] (f : Grid p I → R) {x : Grid q I}
    (hx : x ∉ Set.range (embedGrid h)) : pad h f x = 0 :=
  extend_apply' (f := embedGrid h) f (0 : Grid q I → R) x hx

theorem pad_primitive {f : Grid p I → ℤ} (hf : Q4.Primitive f) :
    Q4.Primitive (pad h f) := by
  intro d hd
  apply hf d
  intro x
  simpa using hd (embedGrid h x)

theorem cast_pad (f : Grid p I → ℤ) :
    (fun x => ((pad h f x : ℤ) : ℚ)) = pad h (fun x => (f x : ℚ)) := by
  funext x
  by_cases hx : x ∈ Set.range (embedGrid h)
  · obtain ⟨y,rfl⟩ := hx
    simp
  · simp only [pad_off h _ hx, Int.cast_zero]

variable [DecidableEq I]

theorem sum_on_face [AddCommMonoid R] (g : Grid q I → R)
    (hg : ∀ x ∉ Set.range (embedGrid h), g x = 0) (j : I) (x : Grid p I) :
    ∑ t, g (embedGrid h (update x j t)) = ∑ t, g (update (embedGrid h x) j t) := by
  refine Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ ?_ ?_
  · intro t ht
    apply hg
    rintro ⟨y,hy⟩
    apply ht
    exact ⟨y j, by simpa [embedGrid] using congrFun hy j⟩
  · intro i
    rw [embedGrid, comp_update]
    rfl

theorem pad_lines [AddCommMonoid R] {f : Grid p I → R} (hf : Lines f) :
    Lines (pad h f) := by
  intro j y
  by_cases he : ∃ t, update y j t ∈ Set.range (embedGrid h)
  · obtain ⟨t,x,hx⟩ := he
    have hs := sum_on_face h (pad h f) (fun _ => pad_off h f) j x
    simp only [pad_apply, hx, update_idem] at hs
    exact hs.symm.trans (hf j x)
  · exact Finset.sum_eq_zero fun t _ => pad_off h f (fun ht => he ⟨t,ht⟩)

theorem pad_circuit {f : Grid p I → ℚ} (hf : Circuit f) :
    Circuit (pad h f) := by
  refine ⟨pad_lines h hf.1, ?_, ?_⟩
  · intro hz
    apply hf.2.1
    funext x
    simpa using congrFun hz (embedGrid h x)
  · intro g hg hs
    have ho : ∀ x ∉ Set.range (embedGrid h), g x = 0 :=
      fun x hx => hs x (pad_off h f hx)
    obtain ⟨k,hk⟩ := hf.2.2 (fun x => g (embedGrid h x))
      (fun j x => (sum_on_face h g ho j x).trans (hg _ _))
      (fun x hx => hs _ (by rw [pad_apply, hx]))
    refine ⟨k,fun x => ?_⟩
    by_cases hx : x ∈ Set.range (embedGrid h)
    · obtain ⟨y,rfl⟩ := hx
      rw [pad_apply, hk]
    · rw [ho x hx, pad_off h f hx, mul_zero]

theorem pad_profile {m H : ℤ} {f : Grid p I → ℤ} (hf : Profile m H f) :
    Profile m H (pad h f) := by
  obtain ⟨hl,hc,hp,⟨x,hx⟩,⟨y,hy⟩,hb⟩ := hf
  refine ⟨pad_lines h hl, by rw [cast_pad]; exact pad_circuit h hc, pad_primitive h hp,
    ⟨embedGrid h x,by rwa [pad_apply]⟩, ⟨embedGrid h y,by rwa [pad_apply]⟩,fun z => ?_⟩
  by_cases hz : z ∈ Set.range (embedGrid h)
  · obtain ⟨u,rfl⟩ := hz
    rw [pad_apply]; exact hb u
  · exact Or.inl (pad_off h f hz)

theorem four_lines [AddCommMonoid R] {f : Grid 4 I → R} :
    Lines f ↔ Q4.Lines f := by simp only [Lines, Q4.Lines, Fin.sum_univ_four]

theorem four_circuit {f : Grid 4 I → ℚ} :
    Circuit f ↔ Q4.Circuit f := by simp only [Circuit, Q4.Circuit, four_lines]

theorem four_profile {m H : ℤ} {f : Grid 4 I → ℤ} :
    Profile m H f ↔ Q4.Profile m H f := by
  simp only [Profile, Q4.Profile, four_lines, four_circuit]

theorem exact_profile (hq : 4 ≤ q) (n : ℕ) :
    ∃ f : Grid q (Fin (11 + Nat.clog 2 (n+1) + Nat.clog 2 (n+2))) → ℤ,
      Profile (2^n) (2^(n+1)) f := by
  obtain ⟨f,hf⟩ := Q4.exact_profile n
  exact ⟨_, pad_profile hq (four_profile.mpr hf)⟩

theorem exact_growth (hq : 4 ≤ q) (D : ℕ) (hd : 12 ≤ D) :
    ∃ f : Grid q (Fin D) → ℤ,
      Profile (2^(2^((D-12)/2)-1 : ℕ)) (2^(2^((D-12)/2) : ℕ)) f := by
  obtain ⟨f,hf⟩ := Q4.exact_growth D hd
  exact ⟨_, pad_profile hq (four_profile.mpr hf)⟩

#print axioms pad_profile
#print axioms exact_growth
end GQ
