# Formal statement map
Fix alphabet q and dimension D. A circuit is a nonzero array with zero line sums whose supported rational kernel is one-dimensional, equivalently nonzero inclusion-minimal support. Primitive means all common integer divisors are units. m,H are attained minimum and maximum nonzero absolute magnitudes.
| Assertion | Lean 4.37.1 entry point |
|---|---|
| q=3, H<3m implies H<=2 and m=1 | TernaryAssembly.FlatCircuit.height_le_two, min_eq_one (Threshold) |
| q=3, all D>=2A+B, A=24*3^10, B=32*3^10: m=2^(2^k+1), H=3m, k=floor((D-B)/A)-2 | LRDiscovery.double_exponential_growth_D6 and FlatProfile (D6Main, Flat) |
| q=3 explicit upper 2^(2^(2D+1)) | LRDiscovery.double_exponential_growth_D6 |
| q=3 real double-log asymptotic | Mathematical corollary of explicit inequalities, not separately formalized as IsTheta |
| q>=4, r=floor((q-1)/2), rH<(r+1)m implies H=1 | GQ.strict_threshold (GThreshold) |
| q>=4 exact critical equality rH=(r+1)m and height (r+1)*2^(2^k-1), k=floor((D-C)/2), C=15+clog2(2q)+clog2(3+3q) | GQ.Rec.critical_attained (GSharp) |
| q>=4 maximum height at equality: binary double-log Theta(D) | GQ.Rec.critical_theta |
| q>=4 cap kappa with 1<=kappa<rho implies max 1; kappa>=rho implies binary double-log Theta(D), rho=(r+1)/r | GQ.Rec.sharp_phase |
| General upper H<=q^(q^D) for primitive circuit | GQ.Circuit.height_le (GUpper) |
The source proofs are the inherited D8/D12 routes. The ternary probability certificate is at least 3^-10; finite tests are not the proof. General alphabet Lean realization uses a width-four auxiliary system and transverse lift, not every detail of the shorter direct paper construction. The interfaces separately encode the same usual circuit notion. The universal theorem below is a distinct result about whole supported kernels.

## Universality and integral presentations (D16)
| Assertion | Formal entry |
|---|---|
| MatrixUniversal q iff q>=3 for q>=2 | GQ.alphabet_threshold |
| One mask and injective cell readout: unique lifts, soundness, generator-preserving presentation over Z | GQ.MatrixUniversal (D16Compiler) |
| Signed rows including repeats, empty slots, width W: construction costs clog2 V+2clog2 R+2clog2 W+2 | GQ.SignedRows.dim and universal (D16RowsFinal) |
| Integer matrix cost C=sum_nonzero(2clog2(|a|+1)+2), dimension clog2(1+V+C)+2clog2(1+R+C)+6 at q=3 | GQ.ternary_sparse_dimension (bounded unique lifts, soundness; same-mask integral equivalence follows from generator argument) |
| Every finitely generated abelian group, and only those, occurs for each q>=3 | GQ.fg_iff_incidence_D16 |
| Binary full mask: Z; omission: trivial group | GQ.binary_coker_classification |
| Full classification threshold | GQ.universal_fg_threshold |
| Matrix universality at ternary despite inability to give two independent inputs using only fixed signed copies | GQ.ternary_separation |

The incidence matrix has lines as rows and permitted cells as columns. The relevant quotient is the **transpose** cokernel, not the plain cokernel. The same mask and selected positions work for all additive commutative groups in Lean Type. FG equivalence uses Type*. The all-q sparse bound with the ternary constant in the paper follows by zero extension, not one direct Lean declaration. The bounded ternary theorem separately gives unique lift and soundness, from which the same-mask presentation implication follows mathematically. A distinct formal route proves MatrixUniversal for q>=4. The lift can sum inputs, so it does not preserve their magnitude set or automatically transfer Graver/circuit minimality.
