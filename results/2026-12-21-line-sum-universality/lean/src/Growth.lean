import LogCircuit
import Upper

namespace LRDiscovery
open TernaryAssembly

/-- A single coarse double-exponential bound, valid for all primitive circuits,
not only the constructed ratio-three family. -/
theorem universal_double_exponential_upper
    (D : ℕ) (f : (Fin D → Fin 3) → ℤ)
    (hc : FlatCircuit (fun x => (f x : ℚ)))
    (hp : ∀ a : ℤ, (∀ i, a ∣ f i) → IsUnit a)
    (x : Fin D → Fin 3) :
    |f x| ≤ (2:ℤ)^(2^(2*D+1) : ℕ) := by
  have hnat : (3:ℕ)^D ≤ 4^D := Nat.pow_le_pow_left (by decide) _
  have he : 2*3^D ≤ (2:ℕ)^(2*D+1) := by
    calc
      2*3^D ≤ 2*4^D := Nat.mul_le_mul_left 2 hnat
      _ = 2^(2*D+1) := by rw [pow_succ, pow_mul]; ring
  calc
    |f x| ≤ (3:ℤ)^(3^D : ℕ) := hc.height_le hp x
    _ ≤ (4:ℤ)^(3^D : ℕ) := pow_le_pow_left₀ (by decide) (by decide) _
    _ = (2:ℤ)^(2*3^D : ℕ) := by rw [pow_mul]; norm_num
    _ ≤ (2:ℤ)^(2^(2*D+1) : ℕ) := pow_le_pow_right₀ (by decide) he

/-- Explicit two-sided theorem. In each sufficiently large dimension an
individual primitive ratio-three circuit has height 3·2^(2^k+1), while
all primitive circuits in that dimension obey the uniform upper bound.
This is the quantifier form of log₂ log₂ F(D)=Θ(D). -/
theorem double_exponential_growth (D : ℕ)
    (hD : 2*compressionA+compressionB ≤ D) :
    (∃ f : (Fin D → Fin 3) → ℤ,
      FlatProfile (2^((D-compressionB)/compressionA-2)) f) ∧
    (∀ f : (Fin D → Fin 3) → ℤ,
      FlatCircuit (fun x => (f x : ℚ)) →
      (∀ a : ℤ, (∀ i, a ∣ f i) → IsUnit a) →
      ∀ x, |f x| ≤ (2:ℤ)^(2^(2*D+1) : ℕ)) :=
  ⟨double_exponential_lower D hD, universal_double_exponential_upper D⟩

#print axioms universal_double_exponential_upper
#print axioms double_exponential_growth
end LRDiscovery
