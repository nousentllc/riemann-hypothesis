# Reviewer 2 revision — verified partial Git recovery

Recovered from exact archive `FM06_Reviewer2_Revision_Package.zip`, SHA-256 `618257e0972a6a34f022fde51a45005f673d07b9c4ba643854af1a6ef1623b7a`. All 36 original manifest entries were verified in the local archive; **17 selected source/receipt files** (including the two previously recovered audit scripts) are now byte-identical to archive members in this directory. [SHA-256 manifest](SHA256SUMS). The [original README](README.md) describes the complete original package and may reference files not imported here; it is preserved unchanged.

| Study | Recovered source | Status |
| --- | --- | --- |
| Paper I r2, record correction | [TeX](manuscripts/01-record-generating-bounds-r2.tex) | Historical, superseded by [source-verified r3](../../bach-huelsbergen/versions/paper-i-r3/01-record-generating-bounds-r3.tex) and W03–W06 extension. |
| Paper II, exact cutoff | [TeX](manuscripts/02-exact-miller-cutoffs-r2.tex) · [integer implementation](code/exact_cutoff.py) | Classical quantitative derivation and finite tests; not a newly checked Lean theorem. |
| Paper III, exporter evaluation | [TeX](manuscripts/03-binder-annotation-fidelity-technical-report.tex) · [fixture](outreach/ExportOrder.lean) · [patch](outreach/lean-export-patch.diff) | Technical report, credits prior upstream work; archival benchmarks, not newly replayed. |
| Paper IV, perspective | [TeX](manuscripts/04-verification-claim-adequacy-perspective.tex) · [protocol](protocol/claim-adequacy-study.md) · [power code](code/mcnemar_power.py) · [planning receipt](receipts/prospective-power.json) | Prospective study only, not preregistered or executed. |

[Original claim ledger](CLAIM-LEDGER.md) · [Envelope verifier](code/verify_record_envelope.cpp) · [original candidate table](receipts/candidate-replacement-table.csv) · [envelope summary](receipts/envelope-summary.json) · [HNF audit code](code/uniform_hnf_sample.py) · [original build log excerpt](receipts/build-validation.txt).

Verify the selected recovery with `sha256sum -c SHA256SUMS` from this directory. The original PDFs, large cutoff/pointwise receipts and nested frozen archives are not all hosted here; recover them using the portable bundle identified in the [unified handoff](../README.md). Unsent correspondence and third-party article PDFs are not redistributed. No scientific claim is upgraded by this import, and no publication or external submission was made.
