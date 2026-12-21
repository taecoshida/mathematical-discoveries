import GPhase
import GAssemblyProfile
import GTileConcrete

namespace GQ.Rec
open Asymptotics Filter
open Q4 (binaryLog)
set_option synthInstance.maxSize 512
variable {q : ℕ}

theorem assembled (hq : 4 ≤ q) : Assembled q := by
  intro n
  exact (concreteTile hq).asm_profile (row q n) (w q n) hq (laws hq n) (primitive q n)
    (ker hq) (min_attained hq n) (max_attained hq n) (abs_bounds hq)

theorem critical_attained (hq : 4 ≤ q) (D : ℕ) (hd : cost q ≤ D) :
    Attains q (critical q) D ((r q+1)*2^(2^((D-cost q)/2)-1 : ℕ)) :=
  attains_of_assembled hq (assembled hq) D hd

theorem critical_theta (hq : 4 ≤ q) :
    (fun D : ℕ => binaryLog (binaryLog (maxHeight q (critical q) D))) =Θ[atTop]
      (fun D : ℕ => (D : ℝ)) :=
  theta_of_assembled hq (assembled hq)

theorem sharp_phase (hq : 4 ≤ q) (κ : ℝ) :
    (1 ≤ κ → κ < rho q → ∀ D, maxHeight q (within κ) D = 1) ∧
    (rho q ≤ κ → (fun D : ℕ => binaryLog (binaryLog (maxHeight q (within κ) D))) =Θ[atTop]
      (fun D : ℕ => (D : ℝ))) :=
  ⟨fun hκ hlt => max_one hq hκ hlt,theta_within hq (assembled hq)⟩

#print axioms assembled
#print axioms critical_attained
#print axioms critical_theta
#print axioms sharp_phase
end GQ.Rec
