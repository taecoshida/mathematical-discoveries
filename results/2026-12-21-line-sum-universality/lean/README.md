# Universality and sharp imbalance thresholds — source companion
Public proof companion to the preprint by Tae Coshida, 21 December 2026 (v1.0). DOI: https://doi.org/10.5281/zenodo.25466797. Contains the three-root, unchanged-source import closure of D6Main, GSharp and D16Threshold; 100 R1 modules plus 61 dependencies from D16. No D17 compression or topology additions. Some earlier ancillary definitions and lemmas are unavoidable transitive imports and are not claims of this paper.
## Replay
Lean 4.37.1 and matching Mathlib v4.37.1 with compiled dependencies; the exact dependency manifest is included. No software installation/network access by this script. Provide the paths, check hashes, and execute:
```sh
export LEAN=/absolute/path/to/lean
export MATHLIB=/absolute/path/to/mathlib
sha256sum -c SHA256SUMS
bash replay.sh > replay.log 2>&1
python3 audit_log.py replay.log
```
Both commands must exit zero. This rebuilds all project modules in a fresh temporary directory, treating warnings as errors. The log audit covers named #print axioms reports (not every declaration); Lean kernel checks proofs.
## Entry points
- D6Main: LRDiscovery.threshold_and_growth_D6, double_exponential_growth_D6, exact_log_bound_D6.
- GSharp: GQ.Rec.critical_attained, critical_theta, sharp_phase.
- D16Threshold: GQ.alphabet_threshold, ternary_sparse_dimension, fg_iff_incidence_D16, universal_fg_threshold, ternary_separation.
- D16RowsFinal: GQ.SignedRows.universal; D16Compiler: MatrixUniversal, rows_to_matrix; D16BinaryPresentation: binary_coker_classification.
The ternary paper double-log statement is deduced from Lean bounds. The short direct all-q growth construction and the extension of ternary sparse dimension budget to all q>=3 by zero extension are mathematical arguments with separate formal routes; see STATEMENT_MAP.md. No implication from universality to magnitude preservation is claimed.
Original companion code is made available under MIT (see LICENSE); Lean and Mathlib are separate dependencies under their respective licenses. The paper is CC BY 4.0 on Zenodo.

## R4 freeze
The 161 mathematical source files, build order and pinned dependency manifest are unchanged from the R2/R3 replay. See verification/R3_STATUS.md for the additional R3 evidence and scope. No new R4 Lean execution or distinct physical-host verification is claimed. The mathematical sources have not changed in the public release; no new build is claimed for the release metadata update.
