import QAddress
namespace Q4
theorem power_dimension (k : ℕ) :
    11 + Nat.clog 2 (2^k) + Nat.clog 2 (2^k + 1) = 12 + 2*k := by
  have hl : k < Nat.clog 2 (2^k + 1) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2 (by omega)
  have hu : Nat.clog 2 (2^k + 1) ≤ k+1 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
    have h : 0 < (2 : ℕ)^k := Nat.pow_pos (by decide)
    rw [pow_succ]
    omega
  rw [Nat.clog_pow _ _ (by decide)]
  omega
end Q4
