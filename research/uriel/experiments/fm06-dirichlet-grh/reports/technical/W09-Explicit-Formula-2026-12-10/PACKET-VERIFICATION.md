# Verification and scope

The report is an eleven-page continuation, with the matching self-contained TeX source. See REPORT-BUILD.md for regeneration and rendered-page review. The formal results are pinned to producer source commits and terminal receipts in results.json and CHECKPOINT.json.

REPORT-SHA256SUMS covers every new report payload file listed in PACKET-MANIFEST.json. Those two self-describing checksum files are excluded from their own payload inventory. The existing evidence/ and source-checkpoint/ directories have independent preservation records and are not re-uploaded by this report release.

From this directory, verify the report payload with:

```sh
sha256sum --check REPORT-SHA256SUMS
```

The six producer archives are preserved in evidence/ with CUSTODY.json, CUSTODY-SHA256SUMS and restore_archive.py. GIT-CUSTODY-READBACK.json records verification of all 114 Git file identities and sizes and 113 manifest entries. The earlier source-checkpoint/ is historical; use the accepted source commits in CHECKPOINT.json for final statements.

LOCAL-DEVELOPMENT-ATTEMPTS.zip preserves fifteen actual local attempts: twelve successful final compiles and three failed attempts, with their source, logs and receipts. LOCAL-HOSTED-OBJECT-READBACK.json compares all twelve final local and hosted objects byte for byte. This uses the same Lean implementation and is not independent replay. DIAGNOSTIC-RECORDS.zip preserves the additional controller, telemetry and receipt-audit readbacks; its adjacent manifest records the archive identity.

interfaces/ preserves the exact previously accepted GlobalEnvelope source and original smoothing-input CSV. INTERFACE-INPUT-READBACK.json verifies all twelve endpoint/cutoff correspondences and the retained smoothing range. This does not prove a middle exclusion. The earlier MIDDLE-INTERFACE-REVIEW.md candidate-status prose is superseded by STATEMENT-REVIEW.md and the terminal receipts.

Document validation, archive custody and local reproducibility do not increase the mathematical acceptance level. The new global and analytic results are K accepted. Independent replay remains NOT_RUN for these roots; all twelve MiddlePremises fields remain open.
