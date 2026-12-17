# Contributing mathematical feedback

Thank you for helping make the research inspectable.

1. Choose the result from the [catalog](README.md#research-catalog-and-verification) and use its exact commit.
2. Read the defined assumptions, conclusion and verification limits. For Lean, use the pinned toolchain and dependency versions from the result repo, and see which declarations were checked. Check the transitive axioms (`#print axioms`) and statement correspondence. A finite computation is not automatically an unrestricted proof.
3. For a correction, a reproducibility issue or a prior-art pointer, [open an issue](https://github.com/taecoshida/mathematical-discoveries/issues/new/choose). Please provide a minimal reproducible example or primary reference, precise theorem/section and affected version. Report only information you are authorized to disclose publicly.
4. For a proposed improvement or correction, open a PR in the source repository when appropriate, linking the issue and distinguishing the original result from the proposed revision. Do not post confidential proofs or correspondence. A PR is not an accepted mathematical result.

To check the public index locally (Python 3.11+, standard library only):

```sh
python scripts/check_catalog.py
python -m unittest discover -s tests -v
python scripts/check_catalog.py --markdown
```

The check is deliberately only structural. It cannot determine whether a theorem, its application, or novelty is correct. Updates to catalog entries require a verified source commit and approval for any new material. See [publication policy](docs/RESEARCH_PUBLICATION.md).
