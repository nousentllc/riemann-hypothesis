# Archived omnibus: Three Verifiable Corrections

**Archival status — retired as an active companion on 10 December 2026.** The three studies are maintained as separate reports:

- [A Correction to Bach and Huelsbergen's Record Generating Bounds](../../standalone-corrections/record-generating-bounds/README.md)
- [Exact Integer Cutoffs in Deterministic Miller Primality Testing](../../standalone-corrections/exact-miller-cutoffs/README.md)
- [Binder Annotation Fidelity in Lean's NDJSON Exporter: A Cross-Toolchain Evaluation](../../standalone-corrections/binder-annotation-fidelity/README.md)

The historical PDFs, TeX sources, reproducibility packages, checksums, and replay receipts in this directory retain their original Git blob IDs. The [original README](README-historical.md) is also retained without modification.

The historical README is reproduced verbatim below. Its “current” labels, numerical scope, and status statements describe the archived v5 edition and are not the status of the standalone reports.

---

## Historical README

# Three Verifiable Corrections

**Later Bach–Huelsbergen campaign:** [source-verified Paper I, W03–W05 and W04/W06](../../../bach-huelsbergen/README.md). Recorded all-order certification reaches 12.2 billion with 21 strict records; the 100-billion frontier is quadratic-only. The later archive preserves this v5 edition. The previously missing Reviewer 2 archive was recovered and verified locally; its [partial Git recovery and complete portable-bundle identity](../../../handoff/README.md) distinguish the later specialist sources from this published companion.

**Current report · v5 · 19 pages**

[PDF](Three-Verifiable-Corrections-v5.pdf) · [Editable TeX](Three-Verifiable-Corrections-v5.tex) · [Reproducibility ZIP](Three-Verifiable-Corrections-v5.zip) · [SHA-256 checksums](SHA256SUMS-v5)

## Results

- **Bach–Huelsbergen records.** The complete sweep over 999,999,997 moduli below one billion found 19 strict records. The maximum, 127, occurs at 313,114,620, 626,229,240 and 939,343,860. Independent subgroup-index checks verified the thresholds at all three moduli. The report compares the full sweep with the published table and its errata. [Sweep results and replay](../../../records/subgroup-record-sweep/README.md)
- **Miller cutoff.** Across 7,854 inputs near cutoff transitions, the tested Linux expression returned 457 cutoffs below the exact floor and 1,270 above it. The macOS counts were 457 and 1,269. At the one differing input, 25,115,272,447,804, the certified floor is 1,903. The tested Linux expression returned 1,904 and the macOS expression returned 1,903. The two tested cutoffs gave the same primality verdicts in the corpus. The report states the error bound required for adding one and describes the exact integer-enclosure method. [macOS and exporter replay](replay.json)
- **Lean exporter.** The two-cache patch eliminated all differences in normalized type and value readbacks for the tested demo and core exports. Stock Lean and verified con-ron accepted all 24 runs across Lean 4.36.0 and the pinned 7 December nightly (16 distinct streams). Nanoda accepted the 12 stable-toolchain runs.
- **Mathlib import benchmarks.** The patch increased raw stream size by 4.83% on the 178,829-entry import and 2.58% on the 409,621-entry import. Stock Lean accepted both builds for both imports. Verified con-ron accepted both builds on the smaller import. Both larger con-ron runs and both smaller Nanoda runs hit memory limits. The stock full-library export stalled. The paper reports timings with repetition counts and distinguishes completed runs from interrupted attempts.

## Reproduce

Extract the ZIP and follow its README. Run the commands below from the extracted root.

- Full sweep with six workers. Run `bash subgroup-record-sweep/reproduce.sh full-replay 6`.
- Baseline and cutoff controls. Run `bash run_all.sh` with C++17, Python and NumPy.
- Check consistency of archived exporter readbacks, digests and verdicts. Run `python3 exporter-repro/verify_receipts.py`. The included `test_exporter.sh` rebuilds and retests the stock, control and patched exporters on the pinned toolchains.
- Recompute the Mathlib import comparisons. Run `python3 exporter-repro/mathlib-benchmark/audit.py` from the extracted ZIP. Its benchmark directory includes the original receipts and the script used to redraw the figure.

[FM-06 monograph](../../connected-edition-evidence-linked/README.md) · [Zenodo archive (v2)](https://doi.org/10.5281/zenodo.24949053)
