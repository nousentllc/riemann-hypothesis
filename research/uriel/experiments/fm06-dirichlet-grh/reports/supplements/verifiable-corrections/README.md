# Three Verifiable Corrections from the FM-06 Program

This companion report and its computational packet were prepared by Anthropic Claude Opus 5.5 under Justin Candler’s direction. They support Chapters 13, 16 and 17 of the [185-page v6 paper](https://doi.org/10.5281/zenodo.24922454).

**Standalone report · v2 · 16 pages**

[Read the short paper (PDF)](Three-Verifiable-Corrections-v2.pdf) · [Editable TeX](Three-Verifiable-Corrections-v2.tex) · [Reproducibility ZIP](Three-Verifiable-Corrections-v2.zip) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24949053)

[Current FM-06 monograph, v7](https://doi.org/10.5281/zenodo.24949703) · [Cited monograph, v6](https://doi.org/10.5281/zenodo.24922454) · [macOS replay receipt](replay.json)

## Results

- **Bach–Huelsbergen Table 1.** The sweep through (10^7) recovers 17 strict records. The 2023 errata credits Steven Finch for the earlier corrections. Two strict records in the 1993 table are missing from the errata list, `G(2,225,685) = 73` and `G(3,442,296) = 79`. The packet also checks the values at all 27 distinct moduli printed across the two lists. The exhaustive record claim ends at (10^7).
- **Miller cutoff.** On the 7,854 transition-adjacent inputs the supplied Linux run found 457 cutoffs below the certified floor and 1,270 above it. Our macOS rerun found 457 below and 1,269 above. The only differing row is `n = 25,115,272,447,804`. Its exact floor is 1,903, Linux returned 1,904, and macOS returned 1,903. Neither run changed a primality verdict in the corpus. The separate single-rounding experiment reproduced 4,185,541 affected integers. The report’s add-one suggestion presupposes a bound on the platform’s numerical error. The exact integer-enclosure routine and the verified Lean reference give the exact endpoint.
- **Lean exporter.** On stock Lean 4.35.0, reversing two roots changed the serialized `lam` binder info for both definitions. Their `forallE` binder info stayed `default` in this fixture. Both stock Lean and verified con-ron accepted both streams. The report’s larger experiments concern Lean 4.36.0. The ZIP carries the proposed cache-key patch. This replay covers the stock fixture and leaves the patch on current Lean and nanoda compatibility open.

## Replay

Extract the ZIP. From its root, run `bash run_all.sh` with a C++17 compiler, Python and NumPy. The macOS rerun matched nine of twelve shipped result files byte for byte. The remaining three record the platform’s floating-point survey. The exporter fixture is under `exporter-repro/`. Its binder reader returns `1` when serialized annotations differ from the source. Check the nonempty streams and both kernel verdicts separately.

The public ZIP preserves the supplied report, sources and result data. It excludes the unsubmitted issue draft and compiled Python cache. Its checksum manifest covers the distributed files.
