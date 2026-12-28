# Hexagon source editions

[Browse all papers](../README.md#hexagon) · [Lean coverage](https://github.com/taecoshida/lean-proofs#hexagon) · [Previous nine-paper snapshot](../hexagon/)

These eight directories contain the TeX files submitted for the revisions dated 28 December 2026. Each has a main.tex entry point. Keep the accompanying bibliography or appendix files in the same directory. Use the versioned Hexagon pages for published PDFs. The Kronecker paper remains in the earlier archive and the Knudsen–Weinberger paper has its own repository. The preprints retain their CC BY 4.0 license.

Run `sha256sum -c SHA256SUMS-20261228` from this directory to check the 12 source files. The hashes cover extracted files, independent of ZIP metadata.

## Maintaining the indexes

1. Confirm the public version on Hexagon and the scope of the formal statements. Keep previous editions and pinned commits accessible.
2. Add new source files under a fresh version ID. Update [current.json](current.json) using commit-specific links. Keep private material outside this public catalog.
3. With both repositories checked out as siblings, run the following from the mathematical-discoveries root using Python 3.9 or later.

```sh
python3 editions/sync.py ../lean-proofs --write
python3 editions/sync.py ../lean-proofs
```

The offline renderer checks IDs, local manuscript paths and commit-link formats. It rejects missing papers and version rollbacks. Review the two diffs and open the linked files before publishing. Check proof coverage separately. This script never commits, pushes, or starts a workflow.
