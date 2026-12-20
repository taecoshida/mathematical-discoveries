# R11 verification

## Statement and proof

| Manuscript assertion | Lean declaration |
| --- | --- |
| Lemma 4, integral decomposition | `SquareHeight.Mixed.RatioTwo.integral_decomposition` in `lean/RatioLower.lean` |
| Theorem 1, exact attained maximum and row sparsity | `PaperAudit.main` and `PaperAudit.eq_formula` |
| Theorem 2, all square heights and binary attainment in the stated dimensions | `PaperAudit.square` and `SquareHeight.Spectrum.spectrum` |

The new declaration assumes that each integer kernel is exactly the integer multiples of its specified generator and that the left generator has a coordinate equal to one. For each row of the residual after subtracting the left-generator term, the right kernel equality supplies an integer coefficient. The statement places no coordinate-value hypothesis on the right generator. The original `mixed_decompose` interface and its callers use the same shared proof.

## Clean replay

Fresh Linux x86-64 working directory, separate from the incremental development build and from the Windows environment of the R10 record. Lean 4.37.0, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`, with Std and no Mathlib. All 14 modules compiled with `--trust=0 -DwarningAsError=true` and passed `leanchecker` replay. The primary audit checked 54 declarations, and the supplement printed dependencies for four more. All dependencies were among `propext`, `Classical.choice` and `Quot.sound`, including those of Lemma 4.

The full finite certificate check passed for 22 mixed cases and 110 square cases, with 122,760 exact row-output equalities. The corrupted control was rejected. These certificates check concrete witnesses.

To reproduce, verify `sha256sum -c SHA256SUMS.txt` first. With Lean 4.37.0 and its `leanchecker` on PATH, run these commands on a fresh copy. The replay updates its local audit logs.

```sh
lean --version
python3 lean/recheck.py
python3 verify.py --full
```

Evidence is in `lean/ClosedForm_Audit.json`, `lean/ClosedForm_Replay.txt`, `lean/R11_Recheck.log` and `R11_Finite_Recheck.json`. The PDF was rebuilt from the R11 TeX source with pdfLaTeX.
