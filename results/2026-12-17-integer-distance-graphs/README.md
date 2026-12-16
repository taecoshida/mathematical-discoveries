# Sharp isometric interval threshold for integer-distance graphs

**Research note R1 · 17 December 2026 · Tae Coshida**

**Status:** AI-assisted research result; the unit-edge theorem has been formally checked in Lean 4.37.0. This is an unrefereed research note. Its academic novelty and significance are not established.

## Statement

Let S be a finite set of positive integers. Define G on the integers by placing an undirected edge between x and y exactly when |x−y| belongs to S, with each edge of length 1. Let G_n be the induced subgraph on {0,...,n−1}.

Let T(S) be the least positive integer T such that G_n is isometric in G for every n≥T. Here, isometric means that whenever two vertices can be joined by a finite walk in G, a walk of the same or smaller length exists in G_n. This definition also handles disconnected graphs.

Write

```text
D = (S−S)_{>0} \ (S ∪ (S+S)).
T(S) = max({1} ∪ { min(p+q : p,q∈S, p−q=d) : d∈D }).
```

The sumset permits repeated summands. An empty set of candidate differences gives T=1. The formula concerns the start of the *entire tail* of good lengths, not simply the first good length.

Examples:

| S | T |
|---|---:|
| {3,5,8} | 8 |
| {5,8} | 13 |
| {3,5,7} | 10 |

With k=|S|, enumerating sums and keeping the minimum sum for each positive difference takes expected O(k²) hash-table operations and O(k²) storage; bit complexity depends on the sizes of the integers.

## Proof outline

The known general vertex-deletion criterion says that removing a vertex preserves all graph distances if and only if each pair of its neighbours can still be joined in at most two edges. See Smith and Zahedi (2025), Lemma 3.3; this criterion itself is not a novelty claim of this note.

Consider deleting the boundary vertex 0 from the graph on {0,...,n}. Its neighbours in the remaining interval are the positive steps in S not exceeding n. Let p>q be two such neighbours, and d=p−q.

- If d belongs to S, the two points are directly adjacent. If d belongs to S+S, there is a two-edge walk staying between the points.
- For any remaining difference d, let t be the least positive member of S for which t+d also belongs to S. Then t≤q. If q>t, the point q−t is a common neighbour inside the remaining interval.
- If q=t, every possible leftward common neighbour is at most 0; the smallest rightward common neighbour is p+t=p+q. Thus this pair obstructs deletion for precisely p≤n<p+q.

Taking the last obstruction over all differences and adding one yields the stated threshold. For lengths at least this threshold, the two interval endpoints can be deleted successively without increasing walk length (reflection handles the other boundary). Any finite walk in G can be enclosed in a sufficiently large interval and trimmed to the intended subinterval. Conversely, the final obstruction exhibits a two-edge walk through the boundary which cannot be matched inside the old interval. This establishes sharpness.

## Formal verification

- [PeriodBoundary.lean](PeriodBoundary.lean): the original, unchanged Lean source.
- [verification.log](verification.log): the original recorded local verification output.
- [lean-toolchain](lean-toolchain): pinned Lean version; no Mathlib dependency.
- Source SHA-256: `a9efa3f5c51e0d23f39c6a0c1948d5b065f8e8572293f43c07fef4d74f48b8f5`.

From this directory, with Lean 4.37.0 installed, run:

```sh
lean -j 1 -E warning -T 400000 -o PeriodBoundary.olean PeriodBoundary.lean
```

The original Windows build and a subsequent local re-run with the same source digest both exited with code 0. The source prints axiom dependencies for the principal declarations. The reported dependencies are only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or custom axiom is reported.

The declaration `PeriodBoundary.finite_equal_weight_exact` proves existence and attainment of the maximum candidate, tail isometry, and minimality for any bounded positive-step predicate. `PeriodBoundary.example_3_5_8` verifies the example T=8. The other declarations describe the individual boundary obstruction, the tail criterion, and vertex deletion.

This verification concerns unit edge lengths. A common positive real weight can mathematically be scaled out, but the conversion to real-valued weights, unequal/zero edge weights, all individual bad lengths, and real-valued Lipschitz extension are outside the Lean scope of this note. An external independent proof-checker and human peer review have not been performed.

## Related literature and novelty question

- J. P. Smith and E. Zahedi, [On distance preserving and sequentially distance preserving graphs](https://irep.ntu.ac.uk/id/eprint/53057/), 2025, Lemma 3.3 and Proposition 3.4. DOI [10.26493/2590-9770.1813.5ce](https://doi.org/10.26493/2590-9770.1813.5ce). The general vertex-deletion criterion and distance-preserving orderings are known.
- V. Chepoi, [On Distance-Preserving and Domination Elimination Orderings](https://doi.org/10.1137/S0895480195291230), 1998. Earlier work on distance-preserving orderings.
- D. Coudert, G. Ducoffe, N. Nisse, and M. Soto Gomez, [On distance-preserving elimination orderings in graphs: Complexity and algorithms](https://doi.org/10.1016/j.dam.2018.02.007), 2018. The existence and computation of elimination orderings in general graphs.
- S. A. Mojallal, J.-H. Jung, G.-S. Cheon, S.-R. Kim, and B. Kang, [Structural properties of Toeplitz graphs](https://arxiv.org/abs/2112.14371), 2022, DOI [10.1016/j.disc.2022.113016](https://doi.org/10.1016/j.disc.2022.113016). The same finite graph class is studied for other structural properties.
- C. Löwenstein, D. Rautenbach, R. Soták, [On Hamiltonian Paths and Cycles in Sufficiently Large Distance Graphs](https://dmtcs.episciences.org/en/articles/1261), 2014. A different asymptotic property of the same graph class.
- S. A. Rankin, [Fine-Wilf graphs and the generalized Fine-Wilf theorem](https://arxiv.org/abs/0906.1780), 2009. The related classical periodicity/connectedness threshold, distinct from preservation of positive shortest-path lengths.

The graph class and the general deletion criterion are known. The proposed contribution is only the explicit sharp interval threshold for this fixed natural boundary ordering and its sum/difference computation. Preliminary searches on Toeplitz graphs, integer-distance graphs, distance-preserving elimination, and Fine–Wilf-type results did not identify an equivalent formula. The literature search is not exhaustive; it does not certify priority.

**Question for specialists:** Is this closed form already known, perhaps under a different terminology, or a direct consequence of another published result? Pointers to literature and corrections are very welcome.

## AI involvement

The research originated in a privately conducted mathematical exploration led by Tae Coshida, with substantial AI assistance in deriving the strengthened formula, developing proofs, performing numerical and formal checks, drafting the explanation, and searching the literature. The Lean code was generated with AI assistance and executed locally. This note is released for inspection and feedback, rather than as a claim of independently understood human-authored proof or a new theorem certified by the mathematical community.
