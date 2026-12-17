# Exact extremal heights of integer kernels under Kronecker products

**Unrefereed research note, manuscript R10 (2026-12-18).** No claim of priority, established novelty, or human peer review. Tae Coshida is the independent research project lead (PI).

[Manuscript (PDF)](manuscript/main.pdf) · [TeX](manuscript/main.tex) · [Formal verification and reproduction](VERIFICATION.md)

## Result

For a finite integer matrix A with a nontrivial integral kernel, let h(A) be the least infinity norm of a nonzero integral kernel vector. For positive factor heights H <= J, the maximum M(H,J) of h(A tensor B), among all finite integer matrices of these heights, is:

- M(1,J)=1.
- For H >= 2, put U=min(H,floor(J/2)). Then M=U-1 exactly when J=2L <= 2H and either (L odd and 4H <= 5L) or (3 divides L and H=L). Otherwise M=U.
- The maximum is attained by binary factors of sizes 2H x (2H+1) and 2J x (2J+1), with at most three ones per row.
- For H >= 2, the square heights h(A tensor A) with h(A)=H are exactly the integers 1 through floor(H/2); all are attained by binary matrices of size 2H x (2H+1).

The proof ranges over all finite dimensions with nontrivial integral kernels, not only binary input matrices. This is an extremal formula, not the height of every pair or a full mixed-height spectrum.

## Evidence

Theorem 1 and Theorem 2 are mapped to the 14 Lean modules under [lean/](lean/). A recorded Lean 4.37.0 build and kernel replay checked both statements, including the exception and sparse attainment. The exact scope and historical logs are described in VERIFICATION.md. The saved finite collision certificates independently expose concrete measurements only, not a general lower-bound proof.

## Related work and status

The manuscript locates the result in detecting matrices, uniquely decodable codes and Kronecker systems. Mow (2009), DOI 10.1109/TIT.2008.2008139, and Li--Liu (2016), DOI 10.1109/TVT.2015.2393434, have been compared at abstract level only; their full texts remain outstanding. Exact novelty is not established. See the manuscript bibliography for further sources and comparison.

Tae Coshida set the research direction and objectives, commissioned checks, coordinated the research record and made dissemination decisions. OpenAI ChatGPT research tools carried out most of the mathematical derivation, Lean development, computation, literature review and writing. Coshida has not personally verified the mathematical proof. The reported Lean replay and AI-assisted audits are the verification evidence; they do not constitute human peer review.

## Licenses

The original manuscript and collision-certificate data are under [CC BY 4.0](LICENSE-CC-BY-4.0.md); the original Lean and Python source code is under [MIT](LICENSE-MIT.txt), insofar as the contributor holds applicable rights. Scope and exclusions are in [LICENSES.md](LICENSES.md). Third-party literature and external software retain their own terms.
