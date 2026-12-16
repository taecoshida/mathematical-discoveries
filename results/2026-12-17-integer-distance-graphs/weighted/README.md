# Weighted extension: sharp isometric interval thresholds

**Research note R2 · 17 December 2026 · Tae Coshida**

**Status:** AI-assisted, unrefereed research note extending [R1 (unit edge costs)](../README.md). The abstract nonnegative-cost theorem below, with concrete natural, integer and rational cost instances, has passed Lean 4.37.0. Novelty and academic significance are not established. The proof uses known distance-preserving vertex-elimination ideas.

## Statement

Let $S$ be a finite set of positive integers, with a finite nonnegative symmetric step cost $w_s$ for each $s\in S$. Join integers of difference $\pm s$ by an undirected edge of cost $w_s$. Let $D_n$ be the shortest-path cost in the induced interval $[1,n]$ and $D$ the corresponding ambient shortest-path cost, using infinity for disconnected pairs. Zero costs are allowed; hence these distances need not separate vertices.

Let $T$ be the smallest positive integer such that, for every $n\ge T$, all pairs of vertices in $[1,n]$ have the same costs under $D_n$ and $D$.

For distinct $q,p\in S$, $q<p$, define

$$m(q,p)=\min\{n\ge p:D_n(q,p)\le w_q+w_p\}.$$

Each cut exists and $p\le m(q,p)\le p+q$. The sharp eventual threshold is

$$T=\max\big(\{1\}\cup\{m(q,p):q,p\in S,\ q<p,\ m(q,p)>p\}\big).$$

The set of lengths at which deletion of one boundary point fails is

$$B=\bigcup_{q<p,\ q,p\in S}[p,m(q,p)-1]_{\mathbb Z}.$$

This set can differ from the set of all individually non-isometric lengths, but the last bad length agrees. For nonempty $S$, if $M=\max S$, then every $n\ge 2M$ is isometric. For any smaller positive $n$, isometry is equivalent to comparing $D_n$ with $D_{2M}$ on the vertices of $[1,n]$. For empty $S$, $T=1$.

| Steps | Costs (in step order) | Exact T |
|---|---|---:|
| 2, 3 | 0, 1 | 4 |
| 1, 3, 6 | 2, 1, 1 | 7 |
| 3, 5, 8 | 1, 1, 1 | 8 |

The first two examples are formalized in the weighted proof. The last is formalized in R1.

## Proof outline

1. Consider deleting the boundary point 0 from $[0,n]$. Its remaining neighbours are the steps in $S$ of size at most $n$. Deletion preserves all distances if and only if each distinct pair $q,p$ of those neighbours admits an internal replacement walk of cost at most $w_q+w_p$. Replace every passage through 0 by such a walk; a return to the same neighbour can be removed by nonnegativity. Conversely, a pair with no replacement exhibits a two-edge ambient walk not reproducible at the same or a lower cost.
2. Because intervals are nested, the replacement condition for any fixed pair is monotone once both neighbours are present. At length $p+q$ the walk $q\to p+q\to p$ supplies the required cost. Thus the bad lengths for that pair form exactly the interval $[p,m(q,p)-1]$, empty if $m=p$.
3. Translation and reflection let us apply the same deletion rule at both endpoints. All interval lengths beyond the last bad boundary length allow successive deletion of the exterior vertices of any ambient finite walk. This preserves or reduces cost, so those intervals are isometric. A bad boundary length itself is not isometric, proving minimality.
4. All the pair cuts are bounded above by $2M$. For the remaining finite lengths, checking against $D_{2M}$ suffices.

For finite nonnegative real edge costs, a walk in a finite induced interval can be reduced to a simple path without increasing cost, so a finite shortest-path minimum exists when the endpoints are connected. The walk-replacement characterization is therefore equivalent to conventional equality of shortest-path costs (also in the disconnected case). This argument is given here mathematically, not as a separate Lean theorem about real-valued extended distances.

## Lean verification and reproduction

The exact unchanged source from R1 is included as a dependency so that this folder is self-contained.

- [PeriodBoundary.lean](PeriodBoundary.lean) — R1 dependency, SHA-256 `a9efa3f5c51e0d23f39c6a0c1948d5b065f8e8572293f43c07fef4d74f48b8f5`.
- [PeriodWeighted.lean](PeriodWeighted.lean) — R2 proof, SHA-256 `b29970c901785e94c36d6e482bc76fb09ce2f4972d0b7e9b764e3a682f9c2516`.
- [verification.log](verification.log) — fresh local build output for both files.
- [lean-toolchain](lean-toolchain) — Lean 4.37.0; no Mathlib dependency.

Run from this folder with the specified Lean version:

```sh
export LEAN_PATH="$PWD"
lean -j 1 -E warning -T 400000 -o PeriodBoundary.olean PeriodBoundary.lean
lean -j 1 -E warning -T 400000 -o PeriodWeighted.olean PeriodWeighted.lean
```

On PowerShell, use `$env:LEAN_PATH=(Get-Location).Path` instead of the first command. Both builds completed successfully in a fresh local Windows folder. The 22 printed theorem dependencies contain only Lean's standard `propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx` or custom axioms.

Principal declarations include `PeriodWeighted.finite_weighted_exact`, `PeriodWeighted.finite_cutoff_iff`, `PeriodWeighted.pair_cut_exists`, `PeriodWeighted.boundary_windows_iff`, `PeriodWeighted.weighted_pair_formula`, and `PeriodWeighted.rational_weighted_exact`.

**Scope:** Lean proves the walk-replacement statement for an abstract type with the specified order and additive-cost laws, with concrete Nat, Int and Rat instances. Ordinary nonnegative real costs satisfy the required mathematical laws, but a concrete real-number Lean instance and the usual shortest-distance equivalence over a real type are **not** formalized here. The earlier research's specialized first-step formulas, associated faster algorithms, and real-valued Lipschitz extension equivalence are not asserted as formally verified. No separate external semantic audit or human peer review has been completed.

## Executable check

[Pair-cut reference implementation](pair_cuts.py) uses binary search and budgeted Dijkstra with exact rational inputs. It is not code extracted from the formal proof. An independently implemented progressive all-pairs shortest-path check, [check_pair_cuts.py](check_pair_cuts.py), compared every pair cut, every boundary-bad length, and the final threshold in 5,095 nonempty cases (4,095 exhaustive small cases and 1,000 seeded random rational cases), with no disagreements. See [pair_cut_audit.json](pair_cut_audit.json). Finite checks supplement rather than replace the proof.

```sh
python pair_cuts.py 2:0 3:1
python check_pair_cuts.py
```

Python 3.10+ with standard library only. The checker intentionally does not contain or rely on the earlier unpublished faster formula.

## Prior work and novelty

- Smith and Zahedi, [On distance preserving and sequentially distance preserving graphs](https://irep.ntu.ac.uk/id/eprint/53057/), 2025, Lemma 3.3. The unit-cost vertex-deletion criterion is known.
- Geisberger, Sanders, Schultes and Delling, [Contraction Hierarchies](https://doi.org/10.1007/978-3-540-68552-4_24), 2008; see [Geisberger's thesis](https://ae.iti.kit.edu/download/diploma_thesis_geisberger.pdf), section 3.1, witness paths. The weighted replacement-path principle is established.
- Rankin, [Fine-Wilf graphs and the generalized Fine-Wilf theorem](https://arxiv.org/abs/0906.1780), 2009. All-zero costs reduce to the known periodicity/connectedness problem.
- Mojallal et al., [Structural properties of Toeplitz graphs](https://arxiv.org/abs/2112.14371), 2022; Löwenstein et al., [On Hamiltonian Paths and Cycles in Sufficiently Large Distance Graphs](https://dmtcs.episciences.org/en/articles/1261), 2014. Both treat this graph family, asking different questions.

The weighted pair-cut formula is a direct application of established local elimination principles to a fixed integer-interval ordering. No priority is claimed for the method, nor is the all-zero case novel. A preliminary search has not identified the exact specialized threshold formula as stated here, but the literature search is not exhaustive and the result may be elementary or already known. The stronger novelty question concerns the explicit unit-cost closed form of [R1](../README.md) and specialized algorithms, not general vertex deletion.

Suggestions of equivalent published results, errors, or improvements are welcome.

## AI involvement

The research was conducted under Tae Coshida's direction with substantial AI assistance in mathematical derivations, proof code, testing, drafting and literature searches. The formal checks and computational comparisons above were actually executed locally. This note is shared for inspection and feedback, without a claim of established academic novelty or independent human authorship of the proof.

