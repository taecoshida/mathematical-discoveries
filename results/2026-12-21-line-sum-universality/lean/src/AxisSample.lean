import AxisDemand
import CompressionBound

/-! Logarithmic-size families from a lower bound on single-demand success.
The finite sampler may assign the same coloring to multiple outcomes. -/
namespace AxisRank
open scoped Classical

variable {T : Type*} [Fintype T] {n : ℕ}

theorem sample_family (trial : T → Label n → Fin 3)
    (ha : ∀ t, Allowed (trial t)) (hT : 0 < Fintype.card T) (m : ℕ) (p : ℝ)
    (hbad : ∀ d : Demand n, (Fintype.card {t : T // ¬ meets d (trial t)} : ℝ) ≤
      (1-p) * (Fintype.card T : ℝ))
    (hm : Real.log (↑((n+3)^2 * ((n+3)^2+1)^2 : ℕ) : ℝ) < p * m) :
    ∃ color : Label n → Fin m → Fin 3, Function.Injective color ∧
      TernaryAssembly.RealizesRows n color ∧ (∀ b, Allowed (fun l => color l b)) ∧
      ∀ x y z : Label n, x ≠ y → x ≠ z → y ≠ z → ¬ Prescribed x y z →
        ∃ b, Rainbow (fun l => color l b) x y z := by
  have hD : 0 < Fintype.card (Demand n) := by
    rw [demand_count]
    positivity
  rw [← demand_count] at hm
  obtain ⟨w,hw⟩ := LRCompression.log_cover (fun d t => meets d (trial t)) m p
    hT hD hbad hm
  let color := fun (l : Label n) (b : Fin m) => trial (w b) l
  have ha' : ∀ b, Allowed (fun l => color l b) := fun b => ha (w b)
  obtain ⟨hi,hr,ht⟩ := family_of_meets color ha' hw
  exact ⟨color,hi,hr,ha',ht⟩

#print axioms sample_family
end AxisRank
