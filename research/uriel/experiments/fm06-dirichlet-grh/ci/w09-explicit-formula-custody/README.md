# Exact explicit formula and GRH artifact custody

This workflow preserves this turn's exact proof and diagnostic artifact ZIPs in `reports/technical/W09-Explicit-Formula-2026-12-10/evidence/`. It includes retained failed attempts and accepted results. Scientific acceptance is read from each study's actual theorem and axiom audit, not inferred from archive custody.

`SOURCES.json` lists pinned run, source commit, artifact ID, size and SHA256. The controller preserves the established strict metadata/byte identity checks, ZIP CRC and duplicate-member checks, and 64 MiB archive-part scheme. Selected readable receipts accompany the complete exact ZIP bytes; missing receipts are explicitly recorded as ABSENT. `restore_archive.py` reconstructs and verifies a complete ZIP from the retained archive manifest.

The prior 15-archive report packet is unchanged. This workflow contains only the new explicit-formula and GRH studies; it does not redownload older archives. The portable public Lean/Mathlib runtime and split runtime exports are excluded.

The source branch and repository are checked by the workflow, and the bot uses an ordinary fast-forward push with its own concurrency group. Coordinate concurrent branch writes during custody publication.
