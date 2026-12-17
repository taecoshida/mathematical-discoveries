# Mathematical Discoveries

Public research notes from Tae Coshida's AI-assisted mathematical exploration. The entries below are research artifacts for inspection, not claims of peer-reviewed publication or priority.

## Results

| Research note | Formal verification | Novelty |
|---|---|---|
| [Sharp isometric interval threshold for integer-distance graphs](results/2026-12-17-integer-distance-graphs/) | Lean 4.37.0: unit-edge theorem checked | Unconfirmed; related general vertex-deletion criterion is known |
| [Weighted extension: sharp isometric interval thresholds](results/2026-12-17-integer-distance-graphs/weighted/) | Lean 4.37.0: abstract nonnegative costs; Nat, Int, Rat instances checked | Unconfirmed; specialization of known weighted elimination ideas |

Each result records its precise statement, supporting proof, reproducibility instructions, closely related literature, and unresolved questions. Corrections and literature pointers are welcome through GitHub Issues.

## Subsequent AI-assisted review (2026-12-17)

The project coordinator received separate Grok and Claude review reports. Grok reported agreement with the unit-cost threshold on 17 tested step sets; Claude reported agreement on all 511 nonempty subsets of {1,…,9} and on 600 weighted examples (including zero and fractional weights), as well as a clean Lean 4.37.0 build. These are reported separate checks; the counts are not pooled, and the raw scripts, logs and immutable reviewed commit identifiers have not been supplied. The reviewers identify familiar graph-deletion and shortest-path principles as prior art. The exact closed forms remain under novelty review, with no human peer review or established priority.
