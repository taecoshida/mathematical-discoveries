# Verification and reproduction

## Universal assertions (Lean 4.37.0, Std)

| Manuscript | Lean declaration/module |
| --- | --- |
| Theorem 1, maximum attained and arbitrary-factor upper bound | `ClosedForm.lean`: `exact_universal_maximum`; `PaperAudit.lean`: `PaperAudit.main` |
| Exact exceptional condition with integer L | `PaperAudit.eq_formula` (natural-number L for positive heights) |
| Binary dimensions, at most three ones per row | `PaperAudit.family_sparse` and `PaperAudit.main` |
| Theorem 2, square-spectrum necessity and attainment | `PaperAudit.square` using `Spectrum.lean` |
| Row-major Kronecker action | `mix_iff`, nested finite sums |

The recorded R9 audit rebuilt 13 original modules and PaperAudit, used Lean with --trust=0 and -DwarningAsError=true, and replayed each in leanchecker. The original declaration audit checked 53 entries; the supplement printed four axiom dependencies. The observed dependencies are standard propext, Classical.choice and Quot.sound. This evidence pertains only to the specified mathematical assertions, not Python, human review, authorship, priority, or novelty.

Files preserved byte-for-byte: lean/ClosedForm_Audit.json, lean/ClosedForm_Replay.txt, lean/PaperAudit.log, lean/PaperChecker.log, and the underlying Lean sources and replay scripts. The toolchain and sources have not been altered since that audit.

To independently reproduce, install Lean 4.37.0 (including leanchecker in PATH) and Python 3. Make a fresh copy of the research note into a scratch directory, enter it and use:

```sh
lean --version
python lean/recheck.py
```

Ensure leanchecker points to the same Lean 4.37.0 distribution; the toolchain file is at the research-note root. A rerun can overwrite the copied historical audit output and creates lean/build/. No Mathlib or external Lean packages are required. The included historical check used Windows; this bundle has not additionally executed on CI or another OS.

## Explicit collision witnesses (finite only)

```sh
python verify.py
python verify.py --full
```

The default checks a small set and rejects one corrupted control. The optional full check inspects the existing 22 mixed witnesses and 110 square witnesses (122,760 row-output equalities); it performs no new enumeration. These files and the recorded historical result are unchanged from the previous preparation. The release-package integrity check does not repeat the full run.

## Manuscript

Source and PDF are R10 bytes. Mathematical content is byte-identical to R9 after excluding only the contributor byline and disclosure/license paragraphs. Neither the Lean files nor the finite certificate files changed. The R10 local run used a JavaScript-hosted pdfTeX 1.40.11 with LaTeX2e 2015/10/01, three passes, and visual inspection of nine pages. Final log had no overfull/underfull boxes or unresolved references. A native pdfLaTeX environment and Hexagon compilation have not been independently exercised. To reproduce with a normal TeX distribution run `pdflatex -interaction=nonstopmode -halt-on-error main.tex` two or three times in a copy of manuscript/. The generated PDF may differ in metadata or typesetting engine version.
