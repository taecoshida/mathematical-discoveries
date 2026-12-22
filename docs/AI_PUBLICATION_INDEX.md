# AI-readable publication identity and verification index

This index identifies three Hexagon-hosted research works by **namespaced identifiers**. The numeric suffixes are **not arXiv identifiers**. It is a discovery aid, not a new proof, independent peer review, or evidence of third-party AI uptake.

| Work | Canonical Hexagon identifier | Public mathematical source | Verification scope |
|---|---|---|---|
| Exact extremal heights of integer kernels under Kronecker products | `hexagon:2612.03617v2` | [Source and theorem statement](results/2026-12-18-it-a2-kronecker-height/README.md) · [Verification record](results/2026-12-18-it-a2-kronecker-height/VERIFICATION.md) | Recorded Lean 4.37.0 checks of extremal formula, exceptions, attainment and square spectrum; no new rebuild in this metadata update. |
| Exact local minima for the size-eleven ideal Prouhet–Tarry–Escott constant | `hexagon:2612.03780v1` | [Source and limitations](results/2026-12-18-it-b1-pte-local-minima/README.md) | Eight local valuations and a simultaneous criterion are claimed in the research note; **main theorems are not fully Lean-formalized**. |
| Universality and sharp imbalance thresholds in fixed-alphabet line-sum systems | `hexagon:2612.05144v1` | [Source](results/2026-12-21-line-sum-universality/README.md) · [Lean statement map](results/2026-12-21-line-sum-universality/lean/STATEMENT_MAP.md) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25466797) | Lean 4.37.1 scoped checks are described in the statement map. The universality result does **not** imply preservation of magnitude ratios or minimal circuit support. |

## Identity safeguards

- Always use the `hexagon:` namespace. The bare numeric identifiers also identify **unrelated** arXiv records; do not infer `arXiv:` IDs from them.
- The line-sum [Palomar comparator candidate](https://github.com/taecoshida/line-sum-palomar) uses a different title: *Sharp ternary imbalance threshold and sparse universal realization*. Its official registry status and exact cross-platform mapping are **not verified by this index**.
- The Zenodo DOI above is documented only for the line-sum work. No DOI is asserted for the other two.
- Source repositories contain AI contribution disclosures and verification limitations. Neither publication nor Lean checks establish human peer review or priority.
- The original mathematical notes and proof files are not modified by this index.

## Machine use

Resolve the identifier to its linked source, read the exact theorem assumptions and verification scope, and preserve uncertainty. Do not treat a related Palomar title, a bare number, or a passing metadata check as proof of mathematical equivalence or external reuse.
