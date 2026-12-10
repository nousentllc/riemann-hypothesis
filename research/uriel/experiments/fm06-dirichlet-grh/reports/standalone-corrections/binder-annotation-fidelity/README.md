# Binder Annotation Fidelity in Lean's NDJSON Exporter: A Cross-Toolchain Evaluation

**Justin Candler · Version 1.0.0 · Published 10 December 2026**

[Zenodo publication / DOI](https://doi.org/10.5281/zenodo.25071983) · [PDF](https://zenodo.org/records/25071983/files/Binder-Annotation-Fidelity-v1.0.0.pdf?download=1) · [Source and evidence ZIP](https://zenodo.org/records/25071983/files/Binder-Annotation-Fidelity-v1.0.0-Source-and-Evidence.zip?download=1) · [Manuscript TeX](manuscript.tex)

Author: Justin Candler, Independent researcher, Nous Enterprises LLC. [ORCID 0009-0000-8579-5495](https://orcid.org/0009-0000-8579-5495).

## Result and scope

This report evaluates the previously reported structural two-cache remedy for binder-annotation loss. It credits the earlier upstream discovery and fix, and separates representation fidelity from kernel soundness and theorem-level axiom dependencies.

The pinned 24-run stable/nightly matrix records stock Lean and con-ron acceptance for all 24 exports; Nanoda has 12 stable acceptances and no nightly verdict. The patch eliminates detected normalized-field discrepancies in the selected tests. Full-Mathlib measurements report a 1.78% raw-byte increase and a 10.3% mean export-time increase across three runs per build. These are workload-specific observations. The historical four-way ablation is parent-reported because its original per-run receipts were not supplied. Release preparation audited retained receipts; it did not rerun the Lean kernels or conduct external peer review.

## Reproduce

**The executable code, data, receipts, package checksums, and complete reproduction instructions are in the [published source-and-evidence ZIP](https://zenodo.org/records/25071983/files/Binder-Annotation-Fidelity-v1.0.0-Source-and-Evidence.zip?download=1).** This repository directory contains the report source and publication metadata; it does not duplicate the evidence archive.

Python 3 and its standard library are sufficient for the receipt audit. From the extracted package root:

```sh
python3 verify_release.py
```

This validates retained payload identities and receipt consistency. The ZIP's README gives the separate toolchain, checker, memory, and source requirements for fresh experimental reruns. Receipt validation does not regenerate the large proof streams or fill the missing historical ablation receipts.

ZIP SHA-256:

```text
429b69f6ae41eaeeb2f23bae54735b56c66a0d29290eccbb45b17b520334bdd9
```

## Citation and repository files

Candler, J. (2026). *Binder Annotation Fidelity in Lean's NDJSON Exporter: A Cross-Toolchain Evaluation* (Version 1.0.0). Zenodo. https://doi.org/10.5281/zenodo.25071983

[Source](manuscript.tex) · [BibTeX](CITATION.bib) · [Citation metadata](CITATION.cff) · [Claim map](CLAIM_MAP.json) · [Research reuse guide](AI_RESEARCH_GUIDE.md) · [Attribution](ATTRIBUTION.md) · [Publication identity](PUBLICATION.json)

The source and metadata are unchanged copies from the published ZIP. Preparation-status fields describe the package's build-time state; the linked Zenodo record is published. Evidence paths in the claim map, source, and reuse guide are relative to the extracted ZIP's root.

Text and original data: [CC BY 4.0](LICENSE). Original code: [MIT](LICENSE-CODE). Third-party terms remain as stated in the evidence package.

This standalone report supersedes the corresponding contribution in the retired omnibus for current citation. [Historical omnibus archive](../../Legacy%20Reports/verifiable-corrections/README.md) · [All reports](../../README.md)
