# Hexagon preprints · 27 December 2026

Nine versioned preprints by Tae Coshida. Each directory contains the original PDF and the files extracted from the Hexagon source archive. The PDF has the local name `paper.pdf`. Its contents and the source files are unchanged. The papers retain their [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) licence.

| Hexagon | Paper and source | Original |
|---|---|---|
| [2612.07427v3](https://hexagonmath.org/2612.07427v3) | [The Logarithmic Order of the Number of Homotopy Types of Simplicial Complexes](2612.07427v3/) | [PDF](2612.07427v3/paper.pdf) |
| [2612.03617v2](https://hexagonmath.org/2612.03617v2) | [Exact extremal heights of integer kernels under Kronecker products](2612.03617v2/) | [PDF](2612.03617v2/paper.pdf) |
| [2612.03780v1](https://hexagonmath.org/2612.03780v1) | [Exact local minima for the size-eleven ideal Prouhet–Tarry–Escott constant](2612.03780v1/) | [PDF](2612.03780v1/paper.pdf) |
| [2612.05144v3](https://hexagonmath.org/2612.05144v3) | [Universality and sharp imbalance thresholds in fixed-alphabet line-sum systems](2612.05144v3/) | [PDF](2612.05144v3/paper.pdf) |
| [2612.08086v1](https://hexagonmath.org/2612.08086v1) | [Kochen–Specker colorability of the rational directions of norm $2^a3^b$](2612.08086v1/) | [PDF](2612.08086v1/paper.pdf) |
| [2612.08097v1](https://hexagonmath.org/2612.08097v1) | [Nonexistence of a Universal Asymptotic Constant for Torsion Realization in Fixed Dimension](2612.08097v1/) | [PDF](2612.08097v1/paper.pdf) |
| [2612.08098v1](https://hexagonmath.org/2612.08098v1) | [Simultaneous Realization of Finite Abelian Groups and Optimal Face-Exchange Distances in Simplicial Complexes](2612.08098v1/) | [PDF](2612.08098v1/paper.pdf) |
| [2612.09049v1](https://hexagonmath.org/2612.09049v1) | [A uniform Poincaré inequality for site updates constrained by connection to a pinned source](2612.09049v1/) | [PDF](2612.09049v1/paper.pdf) |
| [2612.09051v1](https://hexagonmath.org/2612.09051v1) | [One homology deck for any finite list of finite abelian groups](2612.09051v1/) | [PDF](2612.09051v1/paper.pdf) |

## Verification

The [Lean coverage table](https://github.com/taecoshida/lean-proofs#hexagon) describes the scope and limitations of the formal proofs. The proof projects and the versioned paper archive have separate release histories. Successful typesetting says nothing about the mathematical correctness of a claim.

Run `python3 verify.py` here to check all deposited files against [manifest.json](manifest.json). The manifest also records the original source ZIP digests for comparison with the versioned downloads at `https://hexagonmath.org/src/<id>`. The ZIP wrappers are not duplicated here. Use `python3 verify.py --build` to typeset each manuscript in a temporary directory with Tectonic. The first run may fetch TeX resources. The original PDFs are preserved independently of pagination or font differences in a local build.

All nine source trees produced PDFs in a Tectonic test. For 2612.08097v1 the local ec-lmr10 font lacked U+2014 at line 182. A second test with the TeX equivalent `---` in a disposable copy resolved the warning. The deposited source retains the original character.
