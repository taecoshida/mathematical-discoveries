# Exact local minima for the size-eleven ideal Prouhet--Tarry--Escott constant

Research note R9 (2026-12-18), prepared for dissemination.

## Results

For eleven-element multisets A and B in Z_p whose monic root polynomials differ by a nonzero constant C, the minimum valuations at p = 2, 3, 5, 7, 11, 13, 17, 19 are respectively 11, 6, 3, 2, 1, 1, 1, 1. Repeated roots are allowed in the minimum problem. Put M = 422378820864000, the product of the eight prime powers. For any nonzero integer C, M divides C if and only if some common set A of eleven distinct integers has F_A - C split into eleven distinct linear factors over the reals and over Z_p at each of these eight primes, with no rational root.

This is a necessary divisibility condition for an integer ideal PTE pair, **not** the existence of such a pair. Neither irreducibility nor a global gcd is asserted. Candidate novelty concerns the unrestricted dyadic and triadic minima and the exact simultaneous criterion; the symmetric dyadic case and six other lower bounds are not claimed as new. Novelty is inconclusive.

## Reproduction (offline)

* Read the R9 PDF; the TeX is a single self-contained source. With a local modern TeX distribution run pdflatex -no-shell-escape -halt-on-error IT_B1_Exact_Local_Minima_Manuscript_R9.tex twice (continue to stable references). The supplied PDF was built using locally hosted JavaScript pdfTeX 1.40.11 with LaTeX2e; not via the destination service.
* Run python check_witnesses.py (Python 3.10+, no -O). Checks the 44 manuscript centers, 220 center-separation tests, eight negative controls, exact constant, finite-field example scores and normalization counts. Archived R2 joint data are supplementary; this relocated checker does not independently prove the minima at 17 and 19 or redo the larger joint checks. Results: evidence/relocated_checker_results_R9.json.
* Run lean lean/IT_B1_Local_Audit_R6.lean and lean lean/IT_B1_Hensel_Bridge_R7.lean with Lean 4.37.0 and its standard library. No Mathlib needed for these files. Exact previously replayed source and logs are included; 12 and 27 printed declarations respectively, no sorry/admit/native_decide, only standard Lean axioms. These are scoped results, **not** fully formalized main theorems.
* Optional **expensive** finite-field enumeration: powershell -File evidence/rerun_enumeration.ps1 (C# via Add-Type); compare with evidence/IT_B1_Multiplicity_Check_R2.json. There are 83,521 and 47,045,881 normalized forms at 17 and 19. Original output is archived; enumeration was NOT replayed in R8/R9. The manuscript also cites Caley Table 4.2. The wrapper has not been run in R8/R9.
* SHA256SUMS covers the entire candidate directory except itself (use sha256sum -c SHA256SUMS or equivalent hashing).

## Verification limits

Targeted nonblind AI mathematical review at R6; not human peer review. R7 proves a generic integer strong Hensel step and compatible residue towers, including eleven distinct towers at each of eight sharp witnesses, plus scaling, signed unit congruences, two-modulus CRT with Bezout and integer-root exclusion under a stronger gap. The standard PadicInt bridge, lower-bound semantics and exhaustive finite-field certificates, arbitrary-C high-valuation lift, full CRT iteration, and integration with real/rational roots remain unformalized. The older integer-only result is conditionally formal; the two main claims are not certified F-PASS. Three missing originals: Kleiman, Rees--Smyth and Bera--Nair.

Tae Coshida is the independent research project lead (PI), directing the project, commissioning verification, coordinating the record and deciding dissemination. Research development, formalization, computations, literature work and drafting were primarily AI-generated (OpenAI ChatGPT research tools); the manuscript also records a user-reported Claude blind report with unauthenticated protocol. The extent of personal human proof review remains unconfirmed; no independent human proof verification is claimed.

## License

Original manuscript, data and explanatory records: CC BY 4.0 to the extent applicable rights are held. Original Lean, Python, C# and PowerShell code: MIT, subject to the same limitation. Third-party works and dependencies are excluded. See LICENSES.md.
