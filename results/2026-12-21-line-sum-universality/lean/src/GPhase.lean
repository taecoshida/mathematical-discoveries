import GAssembledGrowth
import GThreshold

namespace GQ.Rec
open Asymptotics Filter
open Q4 (binaryLog)
variable {q D : ℕ} {κ : ℝ}

noncomputable def rho (q : ℕ) : ℝ := ((r q : ℝ)+1)/(r q : ℝ)
def within (κ : ℝ) (m H : ℤ) : Prop := (H : ℝ) ≤ κ * (m : ℝ)

theorem unit_profile (q : ℕ) : Profile 1 1 (fun _ : Grid q (Fin 0) => (1:ℤ)) := by
  let a : Grid q (Fin 0) := Fin.elim0
  refine ⟨fun j => Fin.elim0 j,⟨fun j => Fin.elim0 j,?_,?_⟩,?_,⟨a,by simp⟩,⟨a,by simp⟩,?_⟩
  · intro he
    simpa using congrFun he a
  · intro g _ _
    refine ⟨g a,fun x => ?_⟩
    have hx : x = a := funext fun j => Fin.elim0 j
    simp [hx]
  · exact fun _ hd => isUnit_iff_dvd_one.mpr (hd a)
  · intro x
    simp

theorem max_one (hq : 4 ≤ q) (hκ : 1 ≤ κ) (hlt : κ < rho q) (D : ℕ) :
    maxHeight q (within κ) D = 1 := by
  obtain ⟨f,hf⟩ := pad_dimension (by omega : 2 ≤ q) (unit_profile q) (Nat.zero_le D)
  have h1 : Attains q (within κ) D 1 := ⟨1, f, by decide, by simpa [within] using hκ, by simpa using hf⟩
  obtain ⟨m,g,hm,hb,hg⟩ := h1.attained (by omega)
  have hr : 0 < (r q : ℝ) := by exact_mod_cast r_pos hq
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have h := (lt_div_iff₀ hr).mp hlt
  have ht : (r q : ℝ)*((maxHeight q (within κ) D : ℕ) : ℝ) < ((r q : ℝ)+1)*m := by
    calc
      _ ≤ (r q : ℝ)*(κ*m) := by
        apply mul_le_mul_of_nonneg_left _ hr.le
        simpa [within] using hb
      _ = κ*(r q : ℝ)*m := by ring
      _ < _ := mul_lt_mul_of_pos_right h hm'
  have hti : (r q : ℤ)*(maxHeight q (within κ) D : ℤ) < ((r q : ℤ)+1)*m := by
    apply (Int.cast_lt (R := ℝ)).mp
    push_cast
    exact ht
  exact_mod_cast strict_threshold hg hti

theorem critical_within (hq : 4 ≤ q) (hκ : rho q ≤ κ) {m H : ℤ}
    (hm : 0 < m) (he : critical q m H) : within κ m H := by
  have hr : 0 < (r q : ℝ) := by exact_mod_cast r_pos hq
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have he' := congrArg (fun z : ℤ => (z : ℝ)) he
  push_cast at he'
  apply (mul_le_mul_iff_right₀ hr).mp
  calc
    (r q : ℝ)*(H : ℝ) = ((r q : ℝ)+1)*m := he'
    _ ≤ κ*(r q : ℝ)*m := mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mp hκ) hm'.le
    _ = (r q : ℝ)*(κ*m) := by ring

theorem theta_within (hq : 4 ≤ q) (hr : Assembled q) (hκ : rho q ≤ κ) :
    (fun D : ℕ => binaryLog (binaryLog (maxHeight q (within κ) D))) =Θ[atTop]
      (fun D : ℕ => (D : ℝ)) := by
  apply theta_of_lower (N := cost q)
  intro D hd
  refine le_trans (lower_of_assembled hq hr D hd) ?_
  obtain ⟨m,g,hm,hb,hg⟩ := (attains_of_assembled hq hr D hd).attained (by omega)
  have ht : Attains q (within κ) D (maxHeight q (critical q) D) :=
    ⟨m,g,hm,critical_within hq hκ hm hb,hg⟩
  exact ht.le_max (by omega)

#print axioms max_one
#print axioms critical_within
#print axioms theta_within
end GQ.Rec
