# Mathematical Discoveries

Public research notes from Tae Coshida's AI-assisted mathematical exploration. The entries below are research artifacts for inspection, not claims of peer-reviewed publication or priority.

## Hexagon

[All nine versioned preprints through 27 December 2026](hexagon/) include the original PDFs, TeX sources, checksums and instructions for rebuilding. See the [Lean coverage table](https://github.com/taecoshida/lean-proofs#hexagon) for the scope of formal verification.

## Repositories

The mathematical work is spread over the public repositories below. They are independent: none of them needs another one to build. They only link to each other.

| Repository | Content | Used by |
|---|---|---|
| `mathematical-discoveries` (this one) | Index of the results, and the sources of several research notes | Hexagon records 2612.03617, 2612.03780 and 2612.05144 link to fixed commits here |
| [line-sum-palomar](https://github.com/taecoshida/line-sum-palomar) | Lean proofs of two selected line-sum theorems | Palomar entry PALOMAR-2026-12-21-000114 |
| [line-sum-homotopy-types](https://github.com/taecoshida/line-sum-homotopy-types) | Manuscript on the number of homotopy types of simplicial complexes | Hexagon record 2612.07427 and its Zenodo record |
| [rank-query-complexity](https://github.com/taecoshida/rank-query-complexity) | Query complexity of rank classifiers, with Lean proofs | This index |
| [cyclic-probe-optimization](https://github.com/taecoshida/cyclic-probe-optimization) | Separating probes for cyclic words, with Lean proofs | This index; an example in SoftLean |
| [pfaffian-query-complexity](https://github.com/taecoshida/pfaffian-query-complexity) | Two-batch recovery on a Pfaffian level, with Lean proofs | This index |
| [softlean](https://github.com/taecoshida/softlean) | SoftLean, a tool that checks finite mathematical statements | This index |
| [mathematical-theory-genesis](https://github.com/taecoshida/mathematical-theory-genesis) | Prompts and rubric for AI-assisted theory generation | Not linked from elsewhere in these repositories |

Please keep these repository names, and do not rewrite their history: papers and registry entries point to fixed commits.

## Results

| Research note | Formal verification | Novelty |
|---|---|---|
| [Sharp isometric interval threshold for integer-distance graphs](results/2026-12-17-integer-distance-graphs/) | Lean 4.37.0: unit-edge theorem checked | Unconfirmed; related general vertex-deletion criterion is known |
| [Weighted extension: sharp isometric interval thresholds](results/2026-12-17-integer-distance-graphs/weighted/) | Lean 4.37.0: abstract nonnegative costs; Nat, Int, Rat instances checked | Unconfirmed; specialization of known weighted elimination ideas |
| [Exact extremal heights of integer kernels under Kronecker products](results/2026-12-18-it-a2-kronecker-height/README.md) | Lean 4.37.0: exact extremal height and square spectrum | Unconfirmed; Mow and Li–Liu full texts outstanding |
| [Exact local minima for the size-eleven ideal Prouhet–Tarry–Escott constant](results/2026-12-18-it-b1-pte-local-minima/README.md) | Scoped Lean 4.37.0 evidence; complete local and simultaneous theorems not formalized | Unconfirmed; three original texts outstanding |

| [Universality and sharp imbalance thresholds in fixed-alphabet line-sum systems](results/2026-12-21-line-sum-universality/) | Lean 4.37.1: 161 project modules, scoped theorem checks | Qualified; preprint, not peer reviewed. [Zenodo DOI](https://doi.org/10.5281/zenodo.25466797) |

Each result records its precise statement, supporting proof, reproducibility instructions, closely related literature, and unresolved questions. Corrections and literature pointers are welcome through GitHub Issues.

## Subsequent AI-assisted review (2026-12-17)

The project coordinator received separate Grok and Claude review reports. Grok reported agreement with the unit-cost threshold on 17 tested step sets; Claude reported agreement on all 511 nonempty subsets of {1,…,9} and on 600 weighted examples (including zero and fractional weights), as well as a clean Lean 4.37.0 build. These are reported separate checks; the counts are not pooled, and the raw scripts, logs and immutable reviewed commit identifiers have not been supplied. The reviewers identify familiar graph-deletion and shortest-path principles as prior art. The exact closed forms remain under novelty review, with no human peer review or established priority.

## Research catalog and verification

The catalog links to fixed, previously public source snapshots. It does not publish new mathematical claims. The linked note, proof environment and explicit limitations determine the scope of any claimed result; a public repository or a passing metadata check is not peer review.

| Artifact (commit-pinned) | Type |
|---|---|
| [Sharp isometric interval threshold for integer-distance graphs](https://github.com/taecoshida/mathematical-discoveries/blob/21fa2aecac5ee1873abd278f31053c437fdb8a0a/results/2026-12-17-integer-distance-graphs/README.md) | Unrefereed research note |
| [Weighted extension: sharp isometric interval thresholds](https://github.com/taecoshida/mathematical-discoveries/blob/21fa2aecac5ee1873abd278f31053c437fdb8a0a/results/2026-12-17-integer-distance-graphs/weighted/README.md) | Unrefereed research note |
| [Exact deterministic adaptive scalar-query complexity of rank classifiers](https://github.com/taecoshida/rank-query-complexity/blob/8a124454c567c92ce8ed8b233891edc584f8c6cf/README.md) | Unrefereed research note |
| [Optimal separating probes under block dilation of cyclic words](https://github.com/taecoshida/cyclic-probe-optimization/blob/a505f6a2c10c8c1eaa855ef50ffbd69b9c49db16/README.md) | Unrefereed research note |
| [Two-batch recovery on a nonzero Pfaffian level](https://github.com/taecoshida/pfaffian-query-complexity/blob/ef3a8c63f3efda7e17bc8af5a362b008bf592f88/README.md) | Unrefereed research note |
| [SoftLean: portable finite mathematical verification](https://github.com/taecoshida/softlean/blob/ba5c943b5eb9d518defd3bed715c624197e2e4e7/README.md) | Research tool |
| [Exact extremal heights of integer kernels under Kronecker products](https://github.com/taecoshida/mathematical-discoveries/blob/5d18a2dd1f88ad3ee3c8b5d17230c56b4bc2a39b/results/2026-12-18-it-a2-kronecker-height/README.md) | Unrefereed research note |
| [Exact local minima for the size-eleven ideal Prouhet–Tarry–Escott constant](https://github.com/taecoshida/mathematical-discoveries/blob/ef44768d0d12717dbf7d2f90ea1ceba127411cb6/results/2026-12-18-it-b1-pte-local-minima/README.md) | Unrefereed research note |

- [Machine-readable catalog](catalog.json), with evidence-scope and review metadata. The catalog does not independently rerun mathematical proofs.
- [Publication and correction policy](docs/RESEARCH_PUBLICATION.md)
- [How to reproduce, report errors or suggest related literature](CONTRIBUTING.md)
- [Open a report](https://github.com/taecoshida/mathematical-discoveries/issues/new/choose)

For a stable citation, use the artifact's exact commit-linked note above, the title, and the author/contributor information in that note. Check the live catalog for later corrections or superseding versions.
