# The Finite Proof and the Open Premise: From Dirichlet Nonvanishing to Verified Primality

**Version 9 · 11 December 2026 · consolidated research checkpoint**

Read `manuscript/The-Finite-Proof-and-the-Open-Premise-v9.pdf`. Edit `manuscript/The-Finite-Proof-and-the-Open-Premise-v9.tex`. This compact reproduction archive preserves the earlier monograph evidence and adds the accepted continuation, fresh pointwise threshold checks, current publication metadata, and the final build/link audits.

The existing Zenodo family is **10.5281/zenodo.24862573**. The preceding published edition is **v7, 10.5281/zenodo.24949703**. A version-specific DOI for v9 is pending. The preceding DOI identifies different files; no new Zenodo publication is asserted by this package. Rights remain **All rights reserved**, with historical third-party terms preserved. See `LICENSE`, `CITATION.cff`, and `PUBLICATION-METADATA.json`.

## Results and evidence levels

| Result | Scope | Evidence level |
| --- | --- | --- |
| Three original applications | Coefficient-2 Bach bound, Miller witness bound, terminating reference correctness | Same 4,960,411,841-byte export accepted by stock Lean and verified con-ron in the historical record |
| Numerical record envelope | 24 strict records on 3 ≤ n ≤ 100 billion; maximum threshold 167 | Original all-order computational campaign and aggregation receipts |
| New endpoint calculation | Exact thresholds at all 24 listed moduli | Separate CRT-coordinate/Smith-normal-form calculation during v9 preparation |
| Finite generating-witness theorem | 3 ≤ n ≤ ten million, strict above three | Accepted Lean theorem; independent export replay and public producer custody remain incomplete |
| Exact small record census | Moduli 3 ≤ n ≤ 63 | Separate upper/lower Lean witnesses |
| Global sharp composition | Four named roots | Accepted with twelve middle exclusions and explicit Dirichlet nonvanishing still assumed |
| Explicit formula | 32 named roots including the earlier eleven | Real-cutoff formula; no middle-range exclusion is discharged by this count |
| Quantitative cutoff and exporter/statistical studies | Scoped synthesis of five separate papers | Conventional complexity proof, finite experiments, and preserved adverse findings |

The 24 new endpoint checks do not independently establish record status or the full domain. The compact bundle does not contain the multi-gigabyte application proof streams or the complete restricted producer import closure. Their identities, source pins, resource costs, and custody limitations remain explicit. `AI_RESEARCH_GUIDE.md` and `CLAIMS.json` map the main claims to their assumptions and evidence.

## Verify the delivered files

From this extracted directory:

```sh
sha256sum -c SHA256SUMS
python3 -B verify_package.py
```

On macOS, `shasum -a 256 -c SHA256SUMS` checks the same manifest. `SHA256SUMS` covers every distributed file except itself, and uses paths relative to this directory. It is generated after final edits. `verify_package.py` also checks for unlisted files and validates the nested Full100 receipt ZIP.

## Rebuild the PDF

Install LuaLaTeX with the packages in the TeX preamble (including `hyperxmp`, its `luacode` dependency, and normal Latin Modern fonts). Then:

```sh
python3 -B manuscript/build.py --source manuscript/The-Finite-Proof-and-the-Open-Premise-v9.tex --verify-copy
python3 -B audit_pdf.py --tex manuscript/The-Finite-Proof-and-the-Open-Premise-v9.tex --pdf manuscript/The-Finite-Proof-and-the-Open-Premise-v9.pdf --output receipts/v9-pdf-audit-local.json
```

The recorded engine is LuaHBTeX 1.18.0 (TeX Live 2025/dev/Debian). The historical v8 build used LuaHBTeX 1.24.0 (TeX Live 2026). Cross-toolchain PDF bytes need not agree. The new build freezes 2026-12-11, disables shell escape, and uses four passes to stabilize references and XMP byte count, and compares separate clean builds with the same current engine. The source fixes XMP document and instance identifiers; it preserves title, author, version, rights, and explicit DOI-pending status. See `manuscript/build-receipt.json` and `receipts/v9-validation.json` for the actual outcome.

Artwork is in `manuscript/figures/`. For a flat compiler upload, place the source and the eight referenced artwork files together. Source, assets, and the build script fully specify the manuscript build; they are separate from the large proof replay dependencies.

## Repeat the small research checks

```sh
python3 -B manuscript/evidence/v9-continuation/endpoint-check/recheck_endpoints.py
python3 -B replay_primary.py
python3 -B manuscript/evidence/exporter-fidelity/reproduce.py
```

The first requires SymPy and recomputes the 24 pointwise thresholds. The other commands check archived evidence and computations, including the recovered historical exporter streams; they issue no fresh Lean/con-ron acceptance without the separately specified checker binaries and inputs. Existing large proof commands and controls remain in `historical-v8/README.md`, `PROOF-OBJECTS.csv`, and the original evidence directories. The full original v8 ZIP is separately retained with its original hash; it is not nested here.

## Follow the evidence

`EVIDENCE-LINKS.csv` maps the current source callouts to URLs and final PDF pages. `SECTION-GUIDE.csv` is rebuilt from the final PDF outline. The 165 marked callouts, all external PDF links, their visible rectangles, and named internal destinations are checked by `audit_pdf.py`. Anonymous GitHub access is a separate audit in `receipts/anonymous-github-audit-v9-final.json`: 338 public views and 315 bounded raw-file routes. Range responses confirm access to the beginning of the file, rather than its full hash. Selected new receipt snapshots and their full byte hashes are in `manuscript/evidence/v9-continuation/SOURCE-MAP.json`.

`historical-v8/` retains the previous README, manifest, navigation tables, and verification scripts as historical records. Their page numbers and file counts describe v8. The new top-level navigation and receipts describe v9. The evidence and artwork inherited from v8 remain byte-identical unless specifically listed in `receipts/v8-preservation.json`.

## Citation and contribution

Candler, Justin (2026). *The Finite Proof and the Open Premise: From Dirichlet Nonvanishing to Verified Primality*. Version 9. Nous Enterprises LLC. Version-specific Zenodo DOI pending. ORCID: https://orcid.org/0009-0000-8579-5495.

The five separately published specialist papers keep their own titles, DOIs, and licenses. This checkpoint synthesizes their findings and cites them, while preserving the historical contributors and the precise boundaries of the new review. `CHANGELOG.md` records the changes; `ATTRIBUTION.md` describes scholarly attribution; the manuscript appendix describes human–AI collaboration.
