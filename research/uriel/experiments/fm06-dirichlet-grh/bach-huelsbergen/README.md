# Bach–Huelsbergen research campaign

**Current status:** [FM-06 authoritative research ledger](../RESEARCH-LEDGER.md) supersedes all dated status summaries below. Historical counts and claims are retained for provenance. Consult the ledger for accepted results, open obligations, and next execution gates.


FM-06 · archival research checkpoint · 9 December 2026

This directory consolidates the source-verified table correction, W03–W05 investigation, and W04/W06 extension. It preserves reports, editable sources, exact computation code, receipts, the remaining shard plan, and **uncompiled Lean proof candidates**. It is separate from the FM-06 monograph and does not change that monograph's formal claims.

**Archive completeness (updated 9 December):** The earlier packaging pass lacked the exact Reviewer 2 ZIP. It was subsequently recovered locally and all 36 original manifest entries matched. Its four manuscript sources and selected technical files are now available in the [Reviewer 2 recovery index](../handoff/reviewer2-recovery/INDEX.md). The complete portable bundle remains separate from this Git tree. [Lineage](LINEAGE.md) preserves the original packaging limitation; [unified handoff](../handoff/README.md) records the new recovery.

## What the evidence establishes

| Result | Scope and status |
| --- | --- |
| All-order record certification | Recorded computations certify the prefix through **12,200,000,000**, with **21 strict records** and maximum **G(n) = 139**. |
| Quadratic search | Complete through **100,000,000,000 at cutoff 139**; nine primitive quadratic characters produce **11 distinct candidate moduli**, whose exact pointwise thresholds have been checked. |
| Remaining all-order work | **87,780,000,000 minimal-obstruction candidate moduli**, the inclusive interval **12,200,000,001–99,980,000,000**, partitioned into **88 shards**. |
| Separate high-end check | The interval 99,980,000,001–100,000,000,000 excludes odd-order *minimal costs* there. Smaller unsearched costs could divide moduli in this interval; it does not extend the certified prefix. |
| Lean | Source candidates pinned to Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The archived build exited 127 before elaboration. **No kernel acceptance or transitive axiom audit is claimed.** |

**There is no global 100-billion all-order closure.** In particular, (37,764,610,555; 149), (48,194,014,340; 157), and (83,441,524,724; 167) are pointwise results and provisional record candidates. Their global strict-record status remains open. Finite computation, informal mathematical derivation, and Lean kernel proof are distinct evidence levels.

## Read the research

- [Source-verified Paper I, revision 3 (PDF)](versions/paper-i-r3/01-record-generating-bounds-r3.pdf) · [editable source](versions/paper-i-r3/01-record-generating-bounds-r3.tex) · [replacement table](versions/paper-i-r3/source-verified-replacement-table.csv).
- [W03–W05 report (PDF)](versions/w03-w05/Report.pdf) · [source](versions/w03-w05/Report.tex): inverse character search, later-literature engagement, certification through ten billion, and statistical investigation.
- [W04/W06 report (PDF)](versions/w04-w06/Report.pdf) · [source](versions/w04-w06/Report.tex): prime-order reduction, bounded-memory verifier, extension receipts, and formalization targets.
- [21-record table](versions/w04-w06/receipts/records-through-1e10.csv): the same sequence remains certified through 12.2 billion.
- [All 11 pointwise endpoints](versions/w04-w06/receipts/quadratic139-endpoint-table.csv) · [coverage receipt](versions/w04-w06/receipts/extension-summary.json) · [exact shard plan](versions/w04-w06/shard-plan.csv).
- [Prime-order Lean candidate](versions/w04-w06/lean/FM06/PrimeOrder.lean) · [inverse-obstruction candidate](versions/w04-w06/lean/FM06/InverseObstruction.lean) · [formalization status](versions/w04-w06/receipts/formalization-status.json).

## Reproduction and provenance

[REPRODUCIBILITY.md](REPRODUCIBILITY.md) gives verification, materialization, replay, and shard commands. [LINEAGE.md](LINEAGE.md) explains supersession and the missing input. [RIGHTS-AND-SCREENING.md](RIGHTS-AND-SCREENING.md) records exclusions. [SOURCES.md](SOURCES.md) retains citation references without restricted PDFs.

The packaging checks reconciled archived coverage and repeated 6,492 factorization comparisons, the 619-hit positive control, and 11 HNF/primary-rank endpoint checks. The billion-scale sweeps were **not rerun** for packaging. The full-coverage gate exited 3, as expected for the recorded gap. See [validation](validation/packaging-checks.json). This does not constitute outside-team replication or peer review.

Earlier source files and PDFs remain byte-identical. Repeated payloads are represented by relative symbolic links; use the materializer before running scripts that copy their inputs. Historical README files describe their original packages, not this sanitized selection. No new manuscript edition was typeset and no publication deposit was made.

[FM-06 overview](../README.md) · [Reports index](../reports/README.md) · [Earlier companion editions](../reports/supplements/verifiable-corrections/README.md)
