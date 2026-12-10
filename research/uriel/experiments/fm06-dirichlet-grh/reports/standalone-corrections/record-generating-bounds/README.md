# A Correction to Bach and Huelsbergen's Record Generating Bounds

**Justin Candler · Version 1.0.0 · Published 10 December 2026**

[Zenodo publication / DOI](https://doi.org/10.5281/zenodo.25071866) · [PDF](https://zenodo.org/records/25071866/files/Record-Generating-Bounds-v1.0.0.pdf?download=1) · [Source and evidence ZIP](https://zenodo.org/records/25071866/files/Record-Generating-Bounds-v1.0.0-Source-and-Evidence.zip?download=1) · [Manuscript TeX](manuscript.tex)

Author: Justin Candler, Independent researcher, Nous Enterprises LLC. [ORCID 0009-0000-8579-5495](https://orcid.org/0009-0000-8579-5495).

## Result and scope

The report reconstructs the **19 strict records** of the least generating-prime cutoff on **3 through 1,000,000,000, inclusive**. It corrects the record classifications in the 1993 table and its 2023 errata while reproducing their pointwise values and all 84 printed ancillary entries. Complete envelope coverage, exact endpoint checks, and historical full-threshold replay are distinguished.

These are unconditional finite computations. They establish neither an infinite-range bound nor an asymptotic law, and they do not determine the historical cause of the omissions. The independent implementations belong to the same research collaboration; external peer review and outside-team replication are not claimed.

## Reproduce

**The executable code, data, receipts, package checksums, and complete reproduction instructions are in the [published source-and-evidence ZIP](https://zenodo.org/records/25071866/files/Record-Generating-Bounds-v1.0.0-Source-and-Evidence.zip?download=1).** This repository directory contains the report source and publication metadata; it does not duplicate the evidence archive.

Use Python 3.11 or later and install the ZIP's requirements. From the extracted package root:

```sh
python3 -m pip install -r requirements.txt
python3 code/audit_release.py --out run/local-and-receipt-audit.json
```

This recomputes local and ancillary values and reconciles archived receipts. The ZIP's README separately documents the complete envelope replay, the original exact-threshold sweep, and their evidence limits. A receipt check alone is not a fresh global sweep.

ZIP SHA-256:

```text
0bc1dde1e46b8a814c8bc312ca4b4eb06d30aecb6432326d3c765b23c64119df
```

## Citation and repository files

Candler, J. (2026). *A Correction to Bach and Huelsbergen's Record Generating Bounds* (Version 1.0.0). Zenodo. https://doi.org/10.5281/zenodo.25071866

[Source](manuscript.tex) · [BibTeX](CITATION.bib) · [Citation metadata](CITATION.cff) · [Claim map](CLAIM_MAP.json) · [Research reuse guide](AI_RESEARCH_GUIDE.md) · [Attribution](ATTRIBUTION.md) · [Publication identity](PUBLICATION.json)

The source and metadata are unchanged copies from the published ZIP. Preparation-status fields describe the package's build-time state; the linked Zenodo record is published. Evidence paths in the claim map, source, and reuse guide are relative to the extracted ZIP's root.

Text and original data: [CC BY 4.0](LICENSE). Original code: [MIT](LICENSE-CODE). Third-party terms remain as stated in the evidence package.

This standalone report supersedes the corresponding contribution in the retired omnibus for current citation. [Historical omnibus archive](../../Legacy%20Reports/verifiable-corrections/README.md) · [All reports](../../README.md)
