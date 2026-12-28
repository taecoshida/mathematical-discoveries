# Research Timeline

[Tae Coshida](https://orcid.org/0009-0005-8592-8389) · [Research index](README.md) · [Lean coverage](https://github.com/taecoshida/lean-proofs#hexagon) · [Source data](editions/timeline.json)

First appearance means the earliest identified Hexagon version of this work containing the stated result. It does not establish discovery time, priority across publications or peer review. These are AI-assisted preprints. Follow the linked papers for full hypotheses, attribution and prior work.

The overview uses the work’s **publishedAt** in UTC. Each revision links to its own API record. **versionCreatedAt** is reproduced as supplied, without assuming a time zone or a separate release time. For revisions after v1 the exact public release instant remains unconfirmed. For 03617 and 03780 the December 17 and 18 entries are creation dates. Both works were published on December 19 UTC.

The tables include theorem statements and selected consequences. The first-version link opens the original record. Statement and proof links use the indexed edition unless marked archival. Formal links point to related Lean sources or maps, with scope given by the verification index. A dash means no individual mapping here.

| First Hexagon publication (UTC) | Work | Indexed version |
|---|---|---|
| [2026-12-19T16:07:27.036Z](https://hexagonmath.org/api/v1/works/2612.03617) | [Integer kernel heights under Kronecker products](#work-2612-03617) | [2612.03617v2](https://hexagonmath.org/2612.03617v2) |
| [2026-12-19T16:07:33.655Z](https://hexagonmath.org/api/v1/works/2612.03780) | [Local minima for the size-eleven Prouhet–Tarry–Escott problem](#work-2612-03780) | [2612.03780v2](https://hexagonmath.org/2612.03780v2) |
| [2026-12-21T00:38:39.324Z](https://hexagonmath.org/api/v1/works/2612.05144) | [Line sums and sharp imbalance thresholds](#work-2612-05144) | [2612.05144v4](https://hexagonmath.org/2612.05144v4) |
| [2026-12-25T00:58:47.096Z](https://hexagonmath.org/api/v1/works/2612.07427) | [Homotopy types of simplicial complexes](#work-2612-07427) | [2612.07427v4](https://hexagonmath.org/2612.07427v4) |
| [2026-12-26T02:08:19.532Z](https://hexagonmath.org/api/v1/works/2612.08086) | [Kochen–Specker coloring of rational directions](#work-2612-08086) | [2612.08086v2](https://hexagonmath.org/2612.08086v2) |
| [2026-12-26T02:53:20.571Z](https://hexagonmath.org/api/v1/works/2612.08097) | [Torsion realization in fixed dimension](#work-2612-08097) | [2612.08097v2](https://hexagonmath.org/2612.08097v2) |
| [2026-12-26T02:53:40.933Z](https://hexagonmath.org/api/v1/works/2612.08098) | [Simultaneous realization and face exchanges](#work-2612-08098) | [2612.08098v2](https://hexagonmath.org/2612.08098v2) |
| [2026-12-27T04:53:32.160Z](https://hexagonmath.org/api/v1/works/2612.09049) | [Poincaré inequality for a pinned source](#work-2612-09049) | [2612.09049v2](https://hexagonmath.org/2612.09049v2) |
| [2026-12-27T04:53:59.109Z](https://hexagonmath.org/api/v1/works/2612.09051) | [Common homology decks](#work-2612-09051) | [2612.09051v2](https://hexagonmath.org/2612.09051v2) |
| [2026-12-27T22:23:23.304Z](https://hexagonmath.org/api/v1/works/2612.09681) | [Regularization and the Knudsen–Weinberger conjecture](#work-2612-09681) | [2612.09681v1](https://hexagonmath.org/2612.09681v1) |
| [2026-12-28T04:23:22.271Z](https://hexagonmath.org/api/v1/works/2612.09971) | [Counting homotopy types by allowing interference](#work-2612-09971) | [2612.09971v1](https://hexagonmath.org/2612.09971v1) |

<a name="work-2612-03617"></a>

## Integer kernel heights under Kronecker products

[2612.03617v2](https://hexagonmath.org/2612.03617v2) · [Formal entry](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/kronecker-height/Solution.lean) · Extremal heights and square spectrum

| Version | Created (source value) | Metadata |
|---|---|---|
| [v1](https://hexagonmath.org/2612.03617v1) | 2026-12-17 21:10:49 | [API](https://hexagonmath.org/api/v1/works/2612.03617v1) |
| [v2](https://hexagonmath.org/2612.03617v2) | 2026-12-20 18:38:45 | [API](https://hexagonmath.org/api/v1/works/2612.03617v2) |

| First version | Statement | Result | Paper proof | Formal source |
|---|---|---|---|---|
| [v1](https://hexagonmath.org/2612.03617v1) | [Thm 1](https://github.com/taecoshida/mathematical-discoveries/blob/d41465a411821a388967da50e4f039fb5c3ae4da/hexagon/2612.03617v2/main.tex#L43) | Exact extremal height for fixed factor heights | [L261](https://github.com/taecoshida/mathematical-discoveries/blob/d41465a411821a388967da50e4f039fb5c3ae4da/hexagon/2612.03617v2/main.tex#L261) | [Lean](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/kronecker-height/Solution.lean) |
| [v1](https://hexagonmath.org/2612.03617v1) | [Thm 2](https://github.com/taecoshida/mathematical-discoveries/blob/d41465a411821a388967da50e4f039fb5c3ae4da/hexagon/2612.03617v2/main.tex#L59) | Full square spectrum for H ≥ 2 | [L289](https://github.com/taecoshida/mathematical-discoveries/blob/d41465a411821a388967da50e4f039fb5c3ae4da/hexagon/2612.03617v2/main.tex#L289) | [Lean](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/kronecker-height/Solution.lean) |

<a name="work-2612-03780"></a>

## Local minima for the size-eleven Prouhet–Tarry–Escott problem

[2612.03780v2](https://hexagonmath.org/2612.03780v2) · [Formal entry](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/prescribed/Simultaneous.lean) · Prescribed constant and simultaneous local splitting. Global ideal solutions remain outside the claim.

| Version | Created (source value) | Metadata |
|---|---|---|
| [v1](https://hexagonmath.org/2612.03780v1) | 2026-12-18 05:31:58 | [API](https://hexagonmath.org/api/v1/works/2612.03780v1) |
| [v2](https://hexagonmath.org/2612.03780v2) | 2026-12-28 01:49:45 | [API](https://hexagonmath.org/api/v1/works/2612.03780v2) |

| First version | Statement | Result | Paper proof | Formal source |
|---|---|---|---|---|
| [v1](https://hexagonmath.org/2612.03780v1) | [Thm 1](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.03780v2/main.tex#L51) | Eight exact local minima and necessary divisor 422378820864000 | [L70-263](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.03780v2/main.tex#L70-L263) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/obstructions) |
| [v1](https://hexagonmath.org/2612.03780v1) | [Cor 1](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.03780v2/main.tex#L308) | Simultaneous splitting criterion, without a global ideal solution claim | [L320](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.03780v2/main.tex#L320) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/prescribed) |

<a name="work-2612-05144"></a>

## Line sums and sharp imbalance thresholds

[2612.05144v4](https://hexagonmath.org/2612.05144v4) · [Formal entry](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/alphabet/AllThresholds.lean) · Fixed-alphabet threshold theorem. See the coverage notes for the separate realization results.

| Version | Created (source value) | Metadata |
|---|---|---|
| [v1](https://hexagonmath.org/2612.05144v1) | 2026-12-21 00:19:18 | [API](https://hexagonmath.org/api/v1/works/2612.05144v1) |
| [v2](https://hexagonmath.org/2612.05144v2) | 2026-12-22 00:28:14 | [API](https://hexagonmath.org/api/v1/works/2612.05144v2) |
| [v3](https://hexagonmath.org/2612.05144v3) | 2026-12-24 06:54:54 | [API](https://hexagonmath.org/api/v1/works/2612.05144v3) |
| [v4](https://hexagonmath.org/2612.05144v4) | 2026-12-28 01:49:46 | [API](https://hexagonmath.org/api/v1/works/2612.05144v4) |

| First version | Statement | Result | Paper proof | Formal source |
|---|---|---|---|---|
| [v1](https://hexagonmath.org/2612.05144v1) | [Thm 1](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.05144v4/main.tex#L98) | Sharp imbalance thresholds and growth for fixed q ≥ 3 | [L226](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.05144v4/main.tex#L226) · [L688](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.05144v4/main.tex#L688) · [L905-923](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.05144v4/main.tex#L905-L923) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/alphabet) |
| [v1](https://hexagonmath.org/2612.05144v1) | [Thm 9](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.05144v4/main.tex#L985) | Masked universality exactly for q ≥ 3 | [L1027](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.05144v4/main.tex#L1027) · [L1115](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.05144v4/main.tex#L1115) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/alphabet) |
| [v3](https://hexagonmath.org/2612.05144v3) | [Thm 1A](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.05144v4/hia-main.tex#L10) | Least critical dimension by alphabet | [L17](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.05144v4/hia-main.tex#L17) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/companions/line-sum-hia) |
| [v3](https://hexagonmath.org/2612.05144v3) | [Thm 1B](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.05144v4/hia-main.tex#L42) | Realization of rational magnitude ratios in dimension three | [L56](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.05144v4/hia-main.tex#L56) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/magnitudes) |
| [v3](https://hexagonmath.org/2612.05144v3) | [Thm 1C](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.05144v4/hia-main.tex#L63) | Linear order of minimum critical support for q ≥ 5 | [L79](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.05144v4/hia-main.tex#L79) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/critical-support) |

<a name="work-2612-07427"></a>

## Homotopy types of simplicial complexes

[2612.07427v4](https://hexagonmath.org/2612.07427v4) · [Formal entry](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/singular/Statement.lean) · Two proofs of Theorem 1.1 using singular homology and Vietoris comparison

| Version | Created (source value) | Metadata |
|---|---|---|
| [v1](https://hexagonmath.org/2612.07427v1) | 2026-12-25 00:10:43 | [API](https://hexagonmath.org/api/v1/works/2612.07427v1) |
| [v2](https://hexagonmath.org/2612.07427v2) | 2026-12-25 04:31:15 | [API](https://hexagonmath.org/api/v1/works/2612.07427v2) |
| [v3](https://hexagonmath.org/2612.07427v3) | 2026-12-25 06:54:05 | [API](https://hexagonmath.org/api/v1/works/2612.07427v3) |
| [v4](https://hexagonmath.org/2612.07427v4) | 2026-12-28 01:49:44 | [API](https://hexagonmath.org/api/v1/works/2612.07427v4) |

| First version | Statement | Result | Paper proof | Formal source |
|---|---|---|---|---|
| [v1](https://hexagonmath.org/2612.07427v1) | [Thm 1.1](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.07427v4/main.tex#L69) | Logarithmic order for homotopy types (MathOverflow 102587) | [L634](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.07427v4/main.tex#L634) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/singular) |
| [v1](https://hexagonmath.org/2612.07427v1) | [Thm 1.2 (archive)](https://github.com/taecoshida/line-sum-homotopy-types/blob/15a5e228fb4c4b1fa80fd82d2a740afa02db9660/paper.tex#L116) | Original realization for n ≥ 103 | [L861](https://github.com/taecoshida/line-sum-homotopy-types/blob/15a5e228fb4c4b1fa80fd82d2a740afa02db9660/paper.tex#L861) | — |
| [v1](https://hexagonmath.org/2612.07427v1) | [Thm 4.11 (archive)](https://github.com/taecoshida/line-sum-homotopy-types/blob/15a5e228fb4c4b1fa80fd82d2a740afa02db9660/paper.tex#L480) | Matrix reduction for the original local system | [L494](https://github.com/taecoshida/line-sum-homotopy-types/blob/15a5e228fb4c4b1fa80fd82d2a740afa02db9660/paper.tex#L494) | — |
| [v1](https://hexagonmath.org/2612.07427v1) | [Thm 5.6 (archive)](https://github.com/taecoshida/line-sum-homotopy-types/blob/15a5e228fb4c4b1fa80fd82d2a740afa02db9660/paper.tex#L577) | Original same-color separation property | [L580](https://github.com/taecoshida/line-sum-homotopy-types/blob/15a5e228fb4c4b1fa80fd82d2a740afa02db9660/paper.tex#L580) | — |
| [v1](https://hexagonmath.org/2612.07427v1) | [Thm 8.1 (archive)](https://github.com/taecoshida/line-sum-homotopy-types/blob/15a5e228fb4c4b1fa80fd82d2a740afa02db9660/paper.tex#L736) | Integral diagonalization for the original construction | [L743](https://github.com/taecoshida/line-sum-homotopy-types/blob/15a5e228fb4c4b1fa80fd82d2a740afa02db9660/paper.tex#L743) | — |
| [v2](https://hexagonmath.org/2612.07427v2) | [Thm 1.1](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.07427v4/main.tex#L69) | Stronger finite bound for n ≥ 27 and liminf ≥ 3·2⁻¹⁵ | [L634](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.07427v4/main.tex#L634) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/singular) |
| [v2](https://hexagonmath.org/2612.07427v2) | [Thm 1.2](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.07427v4/main.tex#L90) | One-block realization in dimension d ≥ 3 with n ≥ d + 13 | [L597](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.07427v4/main.tex#L597) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/exchange) |
| [v2](https://hexagonmath.org/2612.07427v2) | [Thm 3.4](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.07427v4/main.tex#L372) | Same-color edge separation, both clauses | [L379](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.07427v4/main.tex#L379) | — |
| [v2](https://hexagonmath.org/2612.07427v2) | [Thm 1.5 (archive)](https://github.com/taecoshida/line-sum-homotopy-types/blob/e6648506ace1784ca36baeb5f5dfa7f500dab6a3/paper.tex#L121) | Restricted vertex asymptotic with x bounded away from 1 and log x = o(d) | [L506](https://github.com/taecoshida/line-sum-homotopy-types/blob/e6648506ace1784ca36baeb5f5dfa7f500dab6a3/paper.tex#L506) | — |
| [v3](https://hexagonmath.org/2612.07427v3) | [Thm 1.3](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.07427v4/main.tex#L111) | Many-block realization | [L609](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.07427v4/main.tex#L609) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/exchange) |
| [v3](https://hexagonmath.org/2612.07427v3) | [Thm 1.7](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.07427v4/main.tex#L143) | Uniform asymptotic for all nontrivial finite abelian groups (restricted form in v2) | [L692](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.07427v4/main.tex#L692) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/exchange) |
| [v3](https://hexagonmath.org/2612.07427v3) | [Thm 5.2](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.07427v4/main.tex#L514) | Realization along a track | [L518-594](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.07427v4/main.tex#L518-L594) | — |
| [v3](https://hexagonmath.org/2612.07427v3) | [Cor 1.6](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.07427v4/main.tex#L131) | Fixed-dimensional realization, alternative proof of Newman Question 2 with earlier work credited | [L733](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.07427v4/main.tex#L733) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/exchange) |

<a name="work-2612-08086"></a>

## Kochen–Specker coloring of rational directions

[2612.08086v2](https://hexagonmath.org/2612.08086v2) · [Formal entry](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/descent/AnotherColoring.lean) · Second coloring construction by lattice descent for the specified directions

| Version | Created (source value) | Metadata |
|---|---|---|
| [v1](https://hexagonmath.org/2612.08086v1) | 2026-12-26 01:49:45 | [API](https://hexagonmath.org/api/v1/works/2612.08086v1) |
| [v2](https://hexagonmath.org/2612.08086v2) | 2026-12-28 01:49:45 | [API](https://hexagonmath.org/api/v1/works/2612.08086v2) |

| First version | Statement | Result | Paper proof | Formal source |
|---|---|---|---|---|
| [v1](https://hexagonmath.org/2612.08086v1) | [Thm 2.5](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08086v2/main.tex#L121) | Colorability of S₃(6), yielding Ben-Zvi–Ma–Reyes Question 3.8(B) | [L524](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08086v2/main.tex#L524) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/descent) |
| [v1](https://hexagonmath.org/2612.08086v1) | [Thm 5.7](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08086v2/main.tex#L294) | Height change and unique descent at positive height | [L303](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08086v2/main.tex#L303) | — |
| [v1](https://hexagonmath.org/2612.08086v1) | [Thm 6.3](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08086v2/main.tex#L364) | The coset graph is a tree | [L368](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08086v2/main.tex#L368) | — |
| [v1](https://hexagonmath.org/2612.08086v1) | [Thm 10.1](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08086v2/main.tex#L648) | Equivariant identification with the subdivided Bruhat–Tits tree | [L850](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08086v2/main.tex#L850) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/bruhat) |

<a name="work-2612-08097"></a>

## Torsion realization in fixed dimension

[2612.08097v2](https://hexagonmath.org/2612.08097v2) · [Formal entry](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/powers/PowerLimit.lean) · Direct-power limits. The lower-envelope deduction is in the paper.

| Version | Created (source value) | Metadata |
|---|---|---|
| [v1](https://hexagonmath.org/2612.08097v1) | 2026-12-26 02:45:45 | [API](https://hexagonmath.org/api/v1/works/2612.08097v1) |
| [v2](https://hexagonmath.org/2612.08097v2) | 2026-12-28 01:49:45 | [API](https://hexagonmath.org/api/v1/works/2612.08097v2) |

| First version | Statement | Result | Paper proof | Formal source |
|---|---|---|---|---|
| [v1](https://hexagonmath.org/2612.08097v1) | [Thm 1.1](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08097v2/main.tex#L86) | No universal normalized limit for either vertex minimum when d ≥ 6 | [L456](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08097v2/main.tex#L456) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/kalai) |
| [v1](https://hexagonmath.org/2612.08097v1) | [Thm 1.2](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08097v2/main.tex#L102) | Sparse rank bound over arbitrary fields | [L403](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08097v2/main.tex#L403) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/fixed) |
| [v1](https://hexagonmath.org/2612.08097v1) | [Prop 1.3](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08097v2/main.tex#L130) | Packing limits including direct powers | [L536](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08097v2/main.tex#L536) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/powers) |
| [v2](https://hexagonmath.org/2612.08097v2) | [§5](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08097v2/main.tex#L599) | Lower limit over groups as an infimum of power limits | [L606-613](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08097v2/main.tex#L606-L613) | — |

<a name="work-2612-08098"></a>

## Simultaneous realization and face exchanges

[2612.08098v2](https://hexagonmath.org/2612.08098v2) · [Formal entry](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/schedule/CompleteFamily.lean) · Joint realizations, profile criterion and distance with the stated size assumptions

| Version | Created (source value) | Metadata |
|---|---|---|
| [v1](https://hexagonmath.org/2612.08098v1) | 2026-12-26 02:45:53 | [API](https://hexagonmath.org/api/v1/works/2612.08098v1) |
| [v2](https://hexagonmath.org/2612.08098v2) | 2026-12-28 01:49:45 | [API](https://hexagonmath.org/api/v1/works/2612.08098v2) |

| First version | Statement | Result | Paper proof | Formal source |
|---|---|---|---|---|
| [v1](https://hexagonmath.org/2612.08098v1) | [Thm 2.1](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08098v2/main.tex#L122) | Common intersection criterion and simultaneous realization under the size bound | [L198](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08098v2/main.tex#L198) · [L584](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08098v2/main.tex#L584) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/schedule) |
| [v1](https://hexagonmath.org/2612.08098v1) | [Cor 2.2](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08098v2/main.tex#L147) | Sharp face-exchange distance | [L590](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08098v2/main.tex#L590) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/schedule) |
| [v1](https://hexagonmath.org/2612.08098v1) | [Cor 2.3](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08098v2/main.tex#L160) | Uniform vertex cost | [L624](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.08098v2/main.tex#L624) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/schedule) |

<a name="work-2612-09049"></a>

## Poincaré inequality for a pinned source

[2612.09049v2](https://hexagonmath.org/2612.09049v2) · [Formal entry](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/shore/PinnedGap.lean) · Uniform gap in the strictly supercritical regime and vanishing when the percolation probability is zero

| Version | Created (source value) | Metadata |
|---|---|---|
| [v1](https://hexagonmath.org/2612.09049v1) | 2026-12-27 04:45:19 | [API](https://hexagonmath.org/api/v1/works/2612.09049v1) |
| [v2](https://hexagonmath.org/2612.09049v2) | 2026-12-28 01:49:44 | [API](https://hexagonmath.org/api/v1/works/2612.09049v2) |

| First version | Statement | Result | Paper proof | Formal source |
|---|---|---|---|---|
| [v1](https://hexagonmath.org/2612.09049v1) | [Thm 1](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.09049v2/main.tex#L84) | Supercritical gap for finite pin sets and zero gap when θ(p) = 0 | [L395](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.09049v2/main.tex#L395) | [Lean](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/shore/PinnedGap.lean) |
| [v2](https://hexagonmath.org/2612.09049v2) | [Thm 1](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.09049v2/main.tex#L84) | One lower bound across higher densities and pin sets | [L130](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.09049v2/main.tex#L130) · [L395](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.09049v2/main.tex#L395) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/transfer) |
| [v2](https://hexagonmath.org/2612.09049v2) | [Thm 1](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.09049v2/main.tex#L84) | Second proof via a finite test at lower density | [L419](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.09049v2/main.tex#L419) · [L597](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.09049v2/main.tex#L597) | — |

<a name="work-2612-09051"></a>

## Common homology decks

[2612.09051v2](https://hexagonmath.org/2612.09051v2) · [Formal entry](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/multi/CommonFamily.lean) · Finite-family construction with a common deck of proper induced subcomplexes

| Version | Created (source value) | Metadata |
|---|---|---|
| [v1](https://hexagonmath.org/2612.09051v1) | 2026-12-27 04:45:39 | [API](https://hexagonmath.org/api/v1/works/2612.09051v1) |
| [v2](https://hexagonmath.org/2612.09051v2) | 2026-12-28 01:49:12 | [API](https://hexagonmath.org/api/v1/works/2612.09051v2) |

| First version | Statement | Result | Paper proof | Formal source |
|---|---|---|---|---|
| [v1](https://hexagonmath.org/2612.09051v1) | [Thm 1](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.09051v2/main.tex#L76) | One common deck for any finite family | [L519](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.09051v2/main.tex#L519) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/multi) |
| [v1](https://hexagonmath.org/2612.09051v1) | [Thm 2 (archive)](https://github.com/taecoshida/mathematical-discoveries/blob/d41465a411821a388967da50e4f039fb5c3ae4da/hexagon/2612.09051v1/main.tex#L76) | Original quantitative construction with bit lengths ≥ 2 (see v1) | [L473](https://github.com/taecoshida/mathematical-discoveries/blob/d41465a411821a388967da50e4f039fb5c3ae4da/hexagon/2612.09051v1/main.tex#L473) | — |
| [v1](https://hexagonmath.org/2612.09051v1) | [Thm 3](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.09051v2/main.tex#L110) | Cyclic orders and exponential lower bound for n ≥ 22 | [L301](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.09051v2/main.tex#L301) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/universal) |
| [v2](https://hexagonmath.org/2612.09051v2) | [Thm 2](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.09051v2/main.tex#L84) | Improved bound 1 + 5s + 9B for positive bit lengths | [L472](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.09051v2/main.tex#L472) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/multi) |
| [v2](https://hexagonmath.org/2612.09051v2) | [Cor 4](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.09051v2/main.tex#L119) | Fixed order with prescribed kernel sizes | [L530](https://github.com/taecoshida/mathematical-discoveries/blob/dfaad49ca7d029035cf8d47d7e5f3babb089aa1d/editions/2612.09051v2/main.tex#L530) | [Lean](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87/multi) |

<a name="work-2612-09681"></a>

## Regularization and the Knudsen–Weinberger conjecture

[2612.09681v1](https://hexagonmath.org/2612.09681v1) · [Formal entry](https://github.com/taecoshida/knudsen-weinberger/blob/ae4328d10df43da376f1bd7a3606b97d65c523e7/lean/CLAIMS.md) · Six formal statements. The correspondence with the literature and the examples are argued in the paper.

| Version | Created (source value) | Metadata |
|---|---|---|
| [v1](https://hexagonmath.org/2612.09681v1) | 2026-12-27 22:17:16 | [API](https://hexagonmath.org/api/v1/works/2612.09681v1) |

| First version | Statement | Result | Paper proof | Formal source |
|---|---|---|---|---|
| [v1](https://hexagonmath.org/2612.09681v1) | [Thm 1.1](https://github.com/taecoshida/knudsen-weinberger/blob/ae4328d10df43da376f1bd7a3606b97d65c523e7/paper/KW_Paper_I_Tae_Coshida.tex#L67) | Section comparison and Knudsen–Weinberger Conjecture 1.2 with sequential extension under the stated hypotheses | [L344](https://github.com/taecoshida/knudsen-weinberger/blob/ae4328d10df43da376f1bd7a3606b97d65c523e7/paper/KW_Paper_I_Tae_Coshida.tex#L344) · [L363](https://github.com/taecoshida/knudsen-weinberger/blob/ae4328d10df43da376f1bd7a3606b97d65c523e7/paper/KW_Paper_I_Tae_Coshida.tex#L363) | [Map](https://github.com/taecoshida/knudsen-weinberger/blob/ae4328d10df43da376f1bd7a3606b97d65c523e7/lean/CLAIMS.md) |
| [v1](https://hexagonmath.org/2612.09681v1) | [Thm 1.2](https://github.com/taecoshida/knudsen-weinberger/blob/ae4328d10df43da376f1bd7a3606b97d65c523e7/paper/KW_Paper_I_Tae_Coshida.tex#L87) | Hereditary supports | [L271](https://github.com/taecoshida/knudsen-weinberger/blob/ae4328d10df43da376f1bd7a3606b97d65c523e7/paper/KW_Paper_I_Tae_Coshida.tex#L271) | [Map](https://github.com/taecoshida/knudsen-weinberger/blob/ae4328d10df43da376f1bd7a3606b97d65c523e7/lean/CLAIMS.md) |
| [v1](https://hexagonmath.org/2612.09681v1) | [Thm 3.1](https://github.com/taecoshida/knudsen-weinberger/blob/ae4328d10df43da376f1bd7a3606b97d65c523e7/paper/KW_Paper_I_Tae_Coshida.tex#L199) | Support-decreasing regularization | [L206](https://github.com/taecoshida/knudsen-weinberger/blob/ae4328d10df43da376f1bd7a3606b97d65c523e7/paper/KW_Paper_I_Tae_Coshida.tex#L206) | [Map](https://github.com/taecoshida/knudsen-weinberger/blob/ae4328d10df43da376f1bd7a3606b97d65c523e7/lean/CLAIMS.md) |

<a name="work-2612-09971"></a>

## Counting homotopy types by allowing interference

[2612.09971v1](https://hexagonmath.org/2612.09971v1) · [Formal entry](https://github.com/taecoshida/lean-proofs/blob/33fcba21a496a016e4835db60b280cd57bfa3af1/allowing-interference/Build.lean) · Two-rate construction and cyclic homology, explicit lower bound for n ≥ 46, logarithmic order and double logarithm

| Version | Created (source value) | Metadata |
|---|---|---|
| [v1](https://hexagonmath.org/2612.09971v1) | 2026-12-28 04:10:26 | [API](https://hexagonmath.org/api/v1/works/2612.09971v1) |

| First version | Statement | Result | Paper proof | Formal source |
|---|---|---|---|---|
| [v1](https://hexagonmath.org/2612.09971v1) | [Theorem](https://github.com/taecoshida/lean-proofs/blob/33fcba21a496a016e4835db60b280cd57bfa3af1/allowing-interference/paper/CountingHomotopyTypes.tex#L21) | Separate two-rate proof of 2612.07427 Thm 1.1 with explicit bound for n ≥ 46 | [L25-64](https://github.com/taecoshida/lean-proofs/blob/33fcba21a496a016e4835db60b280cd57bfa3af1/allowing-interference/paper/CountingHomotopyTypes.tex#L25-L64) | [Lean](https://github.com/taecoshida/lean-proofs/blob/33fcba21a496a016e4835db60b280cd57bfa3af1/allowing-interference/Build.lean) |
