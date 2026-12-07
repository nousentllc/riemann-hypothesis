# Three Verifiable Corrections from the FM-06 Program

**Current report · v3 · 16 pages**

[Read the short paper (PDF)](Three-Verifiable-Corrections-v3.pdf) · [Editable TeX](Three-Verifiable-Corrections-v3.tex) · [Reproducibility ZIP](Three-Verifiable-Corrections-v3.zip) · [SHA-256 checksums](SHA256SUMS-v3)

[Current FM-06 monograph, v8](../../connected-edition-evidence-linked/README.md) · [Short report archive, Zenodo v2](https://doi.org/10.5281/zenodo.24949053)

## Results

- **Bach–Huelsbergen Table 1.** The complete sweep over 999,999,997 moduli below one billion recovers 19 strict records and maximum 127. Its first attainment is 313,114,620. The original table and the 2023 errata both carry four nonrecords above ten million. All 27 distinct printed moduli passed independent subgroup-index checks. The report credits Steven Finch for the earlier corrections and cites the prior quadratic-discriminant sequence. [Full-range evidence](../../../records/subgroup-record-sweep/README.md)
- **Miller cutoff.** On the 7,854 transition-adjacent inputs the supplied Linux run found 457 cutoffs below the certified floor and 1,270 above it. Our macOS rerun found 457 below and 1,269 above. The only differing row is `n = 25,115,272,447,804`. Its exact floor is 1,903, Linux returned 1,904, and macOS returned 1,903. Neither run changed a primality verdict in the corpus. The separate single-rounding experiment reproduced 4,185,541 affected integers. The report’s add-one suggestion presupposes a bound on the platform’s numerical error. The exact integer-enclosure routine and the verified Lean reference give the exact endpoint.
- **Lean exporter.** On stock Lean 4.35.0, reversing two roots changed the serialized `lam` binder info for both definitions. Their `forallE` binder info stayed `default` in this fixture. Both stock Lean and verified con-ron accepted both streams. The report’s larger experiments concern Lean 4.36.0. The ZIP carries the proposed cache-key patch. This replay covers the stock fixture and leaves the patch on current Lean and nanoda compatibility open.

## Replay

Extract the ZIP. Run `bash subgroup-record-sweep/reproduce.sh full-replay 6` for the full-range record sweep. For the ten-million baseline and cutoff experiments, run `bash run_all.sh` with a C++17 compiler, Python and NumPy. The [macOS rerun](replay.json) matched nine of twelve shipped result files byte for byte. The remaining three record the platform’s floating-point survey. The exporter fixture is under `exporter-repro/`. Its binder reader returns `1` when serialized annotations differ from the source. Check the nonempty streams and both kernel verdicts separately.

The ZIP includes the v3 report, build inputs, sweep source, raw block digests and other reproduction data. Its checksum manifest covers the distributed files.
