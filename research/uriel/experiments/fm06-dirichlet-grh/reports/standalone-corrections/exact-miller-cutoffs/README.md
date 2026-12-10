# Exact Integer Cutoffs in Deterministic Miller Primality Testing

**Justin Candler · Version 1.0.0 · Published 10 December 2026**

[Zenodo publication / DOI](https://doi.org/10.5281/zenodo.25071897) · [PDF](https://zenodo.org/records/25071897/files/Exact-Miller-Cutoffs-v1.0.0.pdf?download=1) · [Source and evidence ZIP](https://zenodo.org/records/25071897/files/Exact-Miller-Cutoffs-v1.0.0-Source-and-Evidence.zip?download=1) · [Manuscript TeX](manuscript.tex)

Author: Justin Candler, Independent researcher, Nous Enterprises LLC. [ORCID 0009-0000-8579-5495](https://orcid.org/0009-0000-8579-5495).

## Result and scope

A specialization of Nesterenko–Waldschmidt's quantitative theorem gives a uniform separation bound for `2*(ln n)^2` from the integers. The specified exact-cutoff algorithm uses **O(b log b)** working precision and **O(b^3 log^3 b)** schoolbook bit operations, where `b` is the binary length of `n >= 2`.

The finite evidence includes 7,854 transition-neighbor inputs, an ideal-final-rounding census through `2^64` containing 1,748 intervals and 4,185,541 integers, and 224 additional generated inputs up to 8,192 bits. No tested primality verdict changed. The cutoff and complexity proofs are conventional mathematical results. The deterministic primality application assumes the stated GRH-based coefficient-two witness guarantee; no all-input Python proof, new Lean complexity theorem, or discharge of the parent program's global premises is claimed.

## Reproduce

**The executable code, data, receipts, package checksums, and complete reproduction instructions are in the [published source-and-evidence ZIP](https://zenodo.org/records/25071897/files/Exact-Miller-Cutoffs-v1.0.0-Source-and-Evidence.zip?download=1).** This repository directory contains the report source and publication metadata; it does not duplicate the evidence archive.

Use Python 3.10 or later. From the extracted package root:

```sh
python3 -m pip install -r requirements.txt
python3 -B run_audits.py --output reproduced
```

The output directory must be absent or empty. Run without Python optimization flags. The ZIP's README explains the adaptive and fixed-precision checks, independent rational-series comparison, original census regeneration, and historical platform observations.

ZIP SHA-256:

```text
b15120f74cfa86c5ce71cd565303e2296dc9b34608930a13ddcad0705e0e89c4
```

## Citation and repository files

Candler, J. (2026). *Exact Integer Cutoffs in Deterministic Miller Primality Testing* (Version 1.0.0). Zenodo. https://doi.org/10.5281/zenodo.25071897

[Source](manuscript.tex) · [BibTeX](CITATION.bib) · [Citation metadata](CITATION.cff) · [Claim map](CLAIM_MAP.json) · [Research reuse guide](AI_RESEARCH_GUIDE.md) · [Attribution](ATTRIBUTION.md) · [Publication identity](PUBLICATION.json)

The source and metadata are unchanged copies from the published ZIP. Preparation-status fields describe the package's build-time state; the linked Zenodo record is published. Evidence paths in the claim map, source, and reuse guide are relative to the extracted ZIP's root.

Text and original data: [CC BY 4.0](LICENSE). Original code: [MIT](LICENSE-CODE). Third-party terms remain as stated in the evidence package.

This standalone report supersedes the corresponding contribution in the retired omnibus for current citation. [Historical omnibus archive](../../Legacy%20Reports/verifiable-corrections/README.md) · [All reports](../../README.md)
