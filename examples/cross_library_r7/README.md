# Cross-library mathematical regression fixtures

Independent small synthetic examples based on already-public research notes:
[integer-distance graphs](https://github.com/taecoshida/mathematical-discoveries/tree/b326d57608ebd87c8cb2c0b0fe9b466ca9450426/results/2026-12-17-integer-distance-graphs),
[scalar rank queries](https://github.com/taecoshida/rank-query-complexity/tree/8a124454c567c92ce8ed8b233891edc584f8c6cf),
[cyclic separating probes](https://github.com/taecoshida/cyclic-probe-optimization/tree/a505f6a2c10c8c1eaa855ef50ffbd69b9c49db16), and
[SoftLean](https://github.com/taecoshida/softlean/tree/78415249064fcb5767ed9ad3c40b2e7198d2195b).

## Local replay

`python transfer_suite.py` regenerates all fixtures and tests them using only Python 3.11 standard library.
The optional `sage cloud_replay.sage` uses SageMath, NetworkX and GLPK. It was executed by the project on SageMathCell (Sage 10.10, NetworkX 3.6.1). See cloud_result.txt. The cloud run was not performed by an independent researcher.

- **Graph:** 64 unit configurations (including empty steps), six weighted cases with
  zero/rational costs and disconnected components. Compare finite interval all-pairs
  distances with a centered 4M-vertex finite reference. Local checks also compare
  the public weighted pair-deletion criterion. Not a new proof about the infinite graph.
- **Rank:** the local `rank_threshold(query,m,n,t,F)` client uses an explicit row-supported
  scalar oracle, not direct access to the matrix. Exhaustively check 1,497 matrices and 3,506 threshold decisions, over GF(2), GF(3) and GF(4).
  Worst counts [9,8,6], [6,5], [4,3] respectively. Sage independently computes ordinary
  ranks and simulates residual-matrix elimination; the local client explicitly implements the scalar oracle.
  This compares with entrywise reading in the exact noiseless model, not a runtime speedup or a lower-bound proof.
- **Cyclic:** six [PACE 2025 Hitting Set format](https://pacechallenge.org/2025/hs/) files
  and solutions, 21–406 probe vertices, 12 or 16 pair constraints. The two synthetic
  families have optimal probe counts [2,2,1] and [3,2,2] for dilation 1,2,3.
  Lags, source supports, probe IDs and GLPK witnesses are in cyclic_map.json;
  the oracle optimum uses exhaustive combinations of distinct coverage masks.
  The data are not Simon's examples, not official competition instances, and not a hard-instance benchmark.
  The official Java verifier was not run; the program checks roundtrip format and all edges itself.
- **SoftLean:** the generated cyclic_certificate.json is plugin-free. Run
  `python -I /path/to/softlean.py fixtures/cyclic_certificate.json --out replay.json`
  using the pinned SoftLean version (MIT). 12 finite passes (229 applicable cases) and one
  intentional counterexample are expected. The certificate checks supplied unions;
  the generator separately constructs the complete finite domain and verifies each solution.

These examples are suitable for regression testing, educational examples and tool interoperability;
they do not establish scholarly novelty, upstream acceptance, third-party user adoption, nor formal
proofs beyond the separately cited public notes. No third-party source or data is included.
The suite was created with AI assistance under the research direction of Tae Coshida.
See LICENSE.md for the limited-scope license that applies upon authorized publication.
It does not change the licenses of the underlying repositories.
