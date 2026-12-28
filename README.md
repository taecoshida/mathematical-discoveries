# Mathematical Discoveries

Public research notes from Tae Coshida's AI-assisted mathematical exploration. The entries below are research artifacts for inspection, not claims of peer-reviewed publication or priority.

[Tae Coshida](https://orcid.org/0009-0005-8592-8389) · [Lean verification](https://github.com/taecoshida/lean-proofs#hexagon) · [Research protocol](https://github.com/taecoshida/mathematical-theory-genesis) · [Report a correction](CONTRIBUTING.md)

[**Research Timeline**](RESEARCH_TIMELINE.md) · First Hexagon publication times, version history, theorem statements and proofs

## Hexagon

Select a version number to read the preprint. The source links point to fixed commits. Each Lean link opens one entry point for the result, with the full scope described in the [verification index](https://github.com/taecoshida/lean-proofs#hexagon).

<!-- papers:start -->

| Hexagon | Preprint | Sources |
|---|---|---|
| [2612.07427v4](https://hexagonmath.org/2612.07427v4) | Homotopy types of simplicial complexes | [TeX](https://github.com/taecoshida/mathematical-discoveries/tree/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.07427v4) · [Lean](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/singular/Statement.lean) |
| [2612.09681v1](https://hexagonmath.org/2612.09681v1) | Regularization and the Knudsen–Weinberger conjecture | [TeX](https://github.com/taecoshida/knudsen-weinberger/tree/ae4328d10df43da376f1bd7a3606b97d65c523e7/paper) · [Lean](https://github.com/taecoshida/knudsen-weinberger/blob/ae4328d10df43da376f1bd7a3606b97d65c523e7/lean/CLAIMS.md) |
| [2612.08097v2](https://hexagonmath.org/2612.08097v2) | Torsion realization in fixed dimension | [TeX](https://github.com/taecoshida/mathematical-discoveries/tree/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08097v2) · [Lean](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/powers/PowerLimit.lean) |
| [2612.08098v2](https://hexagonmath.org/2612.08098v2) | Simultaneous realization and face exchanges | [TeX](https://github.com/taecoshida/mathematical-discoveries/tree/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08098v2) · [Lean](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/schedule/CompleteFamily.lean) |
| [2612.09051v2](https://hexagonmath.org/2612.09051v2) | Common homology decks | [TeX](https://github.com/taecoshida/mathematical-discoveries/tree/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.09051v2) · [Lean](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/multi/CommonFamily.lean) |
| [2612.09049v2](https://hexagonmath.org/2612.09049v2) | Poincaré inequality for a pinned source | [TeX](https://github.com/taecoshida/mathematical-discoveries/tree/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.09049v2) · [Lean](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/shore/PinnedGap.lean) |
| [2612.08086v2](https://hexagonmath.org/2612.08086v2) | Kochen–Specker coloring of rational directions | [TeX](https://github.com/taecoshida/mathematical-discoveries/tree/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08086v2) · [Lean](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/descent/AnotherColoring.lean) |
| [2612.05144v4](https://hexagonmath.org/2612.05144v4) | Line sums and sharp imbalance thresholds | [TeX](https://github.com/taecoshida/mathematical-discoveries/tree/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.05144v4) · [Lean](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/alphabet/AllThresholds.lean) |
| [2612.03780v2](https://hexagonmath.org/2612.03780v2) | Local minima for the size-eleven Prouhet–Tarry–Escott problem | [TeX](https://github.com/taecoshida/mathematical-discoveries/tree/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.03780v2) · [Lean](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/prescribed/Simultaneous.lean) |
| [2612.03617v2](https://hexagonmath.org/2612.03617v2) | Integer kernel heights under Kronecker products | [TeX](https://github.com/taecoshida/mathematical-discoveries/tree/d41465a411821a388967da50e4f039fb5c3ae4da/hexagon/2612.03617v2) · [Lean](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/kronecker-height/Solution.lean) |
| [2612.09971v1](https://hexagonmath.org/2612.09971v1) | Counting homotopy types by allowing interference | [TeX](https://github.com/taecoshida/lean-proofs/tree/33fcba21a496a016e4835db60b280cd57bfa3af1/allowing-interference/paper) · [Lean](https://github.com/taecoshida/lean-proofs/blob/33fcba21a496a016e4835db60b280cd57bfa3af1/allowing-interference/Build.lean) |

<!-- papers:end -->

[Machine-readable index](editions/current.json) · [Source and update guide](editions/)

The [two-page note](https://hexagonmath.org/2612.09971v1) gives a separate proof of the asymptotic order in [Theorem 1.1](https://hexagonmath.org/2612.07427v4). It tolerates interference from earlier layers and gives a weaker numerical lower bound. [Zenodo v1](https://doi.org/10.5281/zenodo.25704825) · [Verification guide](https://github.com/taecoshida/lean-proofs/tree/main/allowing-interference)

### Earlier editions

[Nine preprints in the 27 December archive](hexagon/) include the original PDFs, TeX sources, checksums and instructions for rebuilding. See the [Lean coverage table](https://github.com/taecoshida/lean-proofs#hexagon) for the scope of formal verification.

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
| [mathematical-theory-genesis](https://github.com/taecoshida/mathematical-theory-genesis) | Prompts and rubric for AI-assisted theory generation | Research methods |
| [lean-proofs](https://github.com/taecoshida/lean-proofs) | Lean developments and verification guides | Versioned preprints and Palomar |
| [knudsen-weinberger](https://github.com/taecoshida/knudsen-weinberger) | Paper and six formal statements | Hexagon 2612.09681 |

Please keep these repository names, and do not rewrite their history: papers and registry entries point to fixed commits.

## Results

The table below preserves early research notes and their original review status. See the [timeline](RESEARCH_TIMELINE.md) and [verification index](https://github.com/taecoshida/lean-proofs#hexagon) for subsequent proofs and editions.

| Research note | Formal verification | Novelty |
|---|---|---|
| [Sharp isometric interval threshold for integer-distance graphs](results/2026-12-17-integer-distance-graphs/) | Lean 4.37.0: unit-edge theorem checked | Unconfirmed; related general vertex-deletion criterion is known |
| [Weighted extension: sharp isometric interval thresholds](results/2026-12-17-integer-distance-graphs/weighted/) | Lean 4.37.0: abstract nonnegative costs; Nat, Int, Rat instances checked | Unconfirmed; specialization of known weighted elimination ideas |
| [Exact extremal heights of integer kernels under Kronecker products](results/2026-12-18-it-a2-kronecker-height/README.md) | Lean 4.37.0: exact extremal height and square spectrum | Unconfirmed; Mow and Li–Liu full texts outstanding |
| [Exact local minima for the size-eleven ideal Prouhet–Tarry–Escott constant](results/2026-12-18-it-b1-pte-local-minima/README.md) | Initial partial checks. [Later proofs](RESEARCH_TIMELINE.md#work-2612-03780) cover all eight minima and simultaneous splitting | Unconfirmed; three original texts outstanding |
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

- [Research note catalog, 18 December 2026](catalog.json), with evidence-scope and review metadata. The catalog does not independently rerun mathematical proofs.
- [Publication and correction policy](docs/RESEARCH_PUBLICATION.md)
- [How to reproduce, report errors or suggest related literature](CONTRIBUTING.md)
- [Open a report](https://github.com/taecoshida/mathematical-discoveries/issues/new/choose)

For a stable citation, use the artifact's exact commit-linked note above, the title, and the author/contributor information in that note. Check the live catalog for later corrections or superseding versions.
