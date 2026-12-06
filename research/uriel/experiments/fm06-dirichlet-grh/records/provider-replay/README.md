# From Finite Certification to the Dirichlet Provider

## Two independently checked source builds

At provider commit `507a75d91d131d627b380df4e32f6e9fb21dd067`, we rebuilt the owner files for `GlobalTheory.LogDerOneProof.logDerOne_holds` and `UpperTheory.Lit.linnik`. The joint export uses only `propext`, `Classical.choice` and `Quot.sound`. Stock Lean accepted the 731,120,730-byte file in 386.735 seconds. Verified con-ron accepted 80,338 declarations in 359.656 seconds. The stream SHA-256 is `c12f5a331819683dba47332e7fef1a04571cc673f15d3862269d61006dd24d69`. The manuscript gives the precise hypotheses and the meanings of the logarithmic derivative and least-prime statements. [Exact types, logs and resource measurements](evidence/fresh-checkers)

The source-directory and repository-root builds used the same pinned sources and compiler. The complete target types agreed for both settings. The repository-root build reproduced all six cached compiled file parts byte for byte. The independently checked export uses the source-directory build, whose private helper names differed. [Source comparison](evidence/source-build-control.json)

## A control for missing proof names

Both kernels accepted a two-theorem export and a 772-byte prefix containing the first theorem alone. A scan of the requested names detected the absent second body. Removing five bytes inside the last record instead produced exit 1 from Lean and exit 3 from con-ron. These observations motivate recording the full requested scope alongside every verifier verdict. [Three streams and six replay records](evidence/coverage-control) · [Control source](ExportCoverageControl.lean)

## How far the original wrapper loaded

We supplied the unmodified wrapper with complete dependency sets from the pinned provider archives. With 25,786 modules in its search directory, Lean requested `Development.AbelianVarietyTheory.Proofs.DivisorProofs.VolGeOfHilbertSamuel`. The requested module reaches 16,623 project modules. Of these, 2,448 were absent from that directory. This diagnostic identifies the next inputs needed to reach the proof. The complete provider theorem and the discharged Bach and Miller statements remain open. [Original wrapper and dependencies](evidence/wrapper-diagnostics.json) · [Reproducible result](result.json)

## Does transparent compression preserve the build?

We restored 8,162 archives and reused 94 previously measured modules. The 65,296 newly restored files agreed with their expanded versions in length and SHA-256. Their allocated file blocks occupied 5.359 GiB as ordinary files and 2.313 GiB after compression. This measures storage on the tested APFS volume. [Measured inventory](evidence/compact-restore.json) · [File digests](evidence/compact-file-inventory.jsonl.gz)

The original wrapper then ran twice with the same 25,786 modules and the same logical contents. On ordinary files Lean requested `Development.AbelianVarietyTheory.Proofs.DivisorProofs.VolGeOfHilbertSamuel` after 111.176 seconds. Repeating the command with transparent compression returned a system-wide open-file error after 249.183 seconds. A preceding compressed run had terminated with a bus error before Lean printed a diagnostic. The experiment establishes hash equality and measures three process outcomes. Its order and shared-host load leave the cause of the differing outcomes unresolved. [Matched commands and diagnostics](evidence/wrapper-storage-comparison.json) · [First termination](evidence/compact-first-termination.json)

## Independent replays after the restart

The two stock 25-name attempts stopped at the same byte. Their complete saved outputs have identical SHA-256 values. Both end inside a record. We selected a complete declaration boundary, audited the expected theorem names and ran each checker on the resulting file. [Restart observations](evidence/restart-observation.json) · [Frozen groups](evidence/bounded-provider-plan.json)

| Export | Selected roots | Stream bytes | Lean, seconds | Verified con-ron, seconds | Declarations |
|---|---:|---:|---:|---:|---:|
| [saved-first-3](evidence/bounded/saved-first-3) | 3 | 687,122,739 | 173.213 | 89.017 | 78,579 |

The bounded schedule accounts for 3 distinct names of 25 with paired terminal verdicts. Each listed stream used only the three standard axioms. The earlier source-built pair has separate receipts and overlaps this selection. [Root-by-root result](result.json)

## Scope of the verification

Lean resolved 25 selected provider declarations and printed the same three axioms for each. The two source-built theorems have paired verifier verdicts. The table above records each additional stream. The 25-target export is a separate experiment. All 15 original finite schedules and the conditional Bach and Miller applications have already passed both checkers. [Exact provider readback](evidence/checkers/readback.log) · [Joined finite proof](../remaining/REPORT.md)

*From Finite Certification to the Dirichlet Provider* contains 19 new numbered pages on the provider and 37 pages from the finite-certification study. [PDF](../../reports/Legacy%20Reports/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.pdf) · [Editable TeX](../../reports/Legacy%20Reports/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.tex) · [Reproduction package](../../reports/Legacy%20Reports/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.zip) · [Commands](REPRODUCE.md)
