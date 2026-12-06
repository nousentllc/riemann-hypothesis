# The Finite Proof and the Open Premise

**Conditional Replay and Provider Trace Edition · Revised Table 1 comparison · 5 December 2026 · Author review.** The [primary manuscript](manuscript/) includes the PDF and editable LuaLaTeX. The [review guide](REVIEW.md) identifies the changed pages. The [section guide](SECTION-GUIDE.csv) maps labels to printed and physical PDF pages.

The [edition receipt](edition-replay.json) identifies both edited documents and the parent archive. The prior conditional-replay receipt is preserved in [the historical comparison record](manuscript/evidence/table1-errata/parent-edition-replay.json).

## Comparing the original table, Bach’s errata and the finite sweep

Read the revised [Table 1 note](companions/Bach-Huelsbergen-Table-1.pdf) or its [editable source](companions/Bach-Huelsbergen-Table-1.tex). The [archived output](manuscript/evidence/table1-errata/comparison.json) distinguishes complete record status through ten million from pointwise subgroup verification. Reproduce the comparison with Python 3.11 or later. To rebuild both revised PDFs from source, run the second command with LuaLaTeX on PATH.

    python3 -B replay_errata.py
    python3 -B verify.py --build

The [source identities](manuscript/evidence/table1-errata/sources.json) give the DOI, pages and SHA-256 digests of the two inspected PDFs. Bach’s [errata dated 20 February 2023](https://pages.cs.wisc.edu/~bach/errata.pdf#page=5) explicitly credits Steven Finch. The archive contains the 19 factual modulus–threshold pairs transcribed from its replacement table. The original 23 pairs are in the Bach evidence directory. Both supplied transcriptions were compared against their respective PDF pages.

The previous 166-page Arb certificate edition is preserved at [its Git checkpoint](https://github.com/nousentllc/riemann-hypothesis/tree/178395781bdbb4514de2e8ef2c35839525018acb/research/uriel/experiments/fm06-dirichlet-grh/reports/connected-edition-bach-companion). Its PDF SHA-256 is a3c9aeac00fb5a6560e8905fae83a244437ee1e92160ccf6b53e54e076a54195 and its ZIP SHA-256 is 8991e49afd169057e26168238c225dcb767c612e4e0512da90f8afc4a44a09d1.

## Repeat the checks specific to this edition

From this directory run the following with Python 3.11 or newer.

    python3 -B replay_edition.py

The script reconciles the conditional terminal receipts with the earlier timestamped observation, reruns the finite lift search, checks the five proof objects against their receipts, joins the sampled offsets, repeats three fits and compares 999,998 threshold values. It reads the archived logs for historical checker runs. An optional second argument pair, described by `python3 replay_edition.py --help`, verifies both original conditional exports when you have them. The [public evidence inputs](manuscript/evidence/provider-trace-edition/) include the complete reproducibility ZIP for *Inside One Lean Kernel Call*. Its README gives the commands for regenerating the plot and reviewing the declaration source. Evidence for the conditional comparison and provider trace is pinned at [a4dc6483](https://github.com/nousentllc/riemann-hypothesis/commit/a4dc64830a00b6578d18c7add304f63c49b90fa9).

## Two companion notes

The earlier standalone **Bach-Certificate-Replay.zip** contains the preceding versions of the two notes, all 36 parity margins, both finite-table implementations, the original numerical inputs and the Smith normal form checks. Use the included `python replay_bach.py --full` to regenerate the three independent checks and the proof table.

Section 17.1 connects the ERH argument for the sharp weak coprime bound to the reconstruction of the 1993 record table. Its footnote gives the distinction between checking a value and checking its record status. The Chapter 1 historical footnote points to this work. The evidence directory includes a source-and-data archive. It retains the original bytes of the calculation inputs, software and measured outputs. The companion PDFs and TeX in companions/ are the revised scientific notes.

- [The sharp coefficient in Bach’s Theorem 3](companions/Bach-Theorem-3.pdf) and [editable source](companions/Bach-Theorem-3.tex)
- [Bach and Huelsbergen’s Table 1](companions/Bach-Huelsbergen-Table-1.pdf) and [editable source](companions/Bach-Huelsbergen-Table-1.tex)
- [Independent audit, commands and assumptions](manuscript/evidence/bach-companions/README.md)

Run `python replay_bach.py --full` with python-flint 0.9.0, SymPy 1.13.3 and a C++17 compiler. For individual steps, use the following commands. In `manuscript/evidence/bach-companions/`, run `python check_finite.py bach-inputs.zip` and `python check_margins.py bach-inputs.zip`. Compare the JSON outputs with `finite.json` and `arb-paired.json`. Regenerate the separate 23-value Smith normal form check with SymPy and `python check_printed.py`. For the correspondence PDFs, compile the named TeX files in `companions/` three times with LuaLaTeX. Keep the accompanying certificate table and original logo in that directory.

Chapter 16, Section 16.4, compares the displayed signature in an export against the declaration in its compiled environment. Table 16.3 isolates each of the two cache changes and records the shared residual in the two Mathlib closures. The [exporter evidence and reproduction instructions](manuscript/evidence/exporter-fidelity/README.md) include all 26 outputs and both checker verdicts for each. Chapter 1 adds the author-approved historical footnote and works through a factor split modulo eight.

Chapter 11 reconstructs the 3.5085-hour paging interval from 422 observations. It reports process CPU counters separately from service-level device counters. Chapter 13 gives the complete integer count for one nearest-binary64 rounding followed by a floor on the inclusive interval from 2 through 2^64. It compares those results with the observed expression on the Mac stress corpus. The brief observations on the zram compression ratio and distance to the nearest cutoff step appear beside their respective analyses.

## Verify the delivered files

Extract the ZIP into an empty directory. Run these commands from the directory containing this README. The default check uses only Python's standard library and verifies every file listed in the package manifest. The checksum of the ZIP itself is reported in the separate editorial verification receipt.

    python3 -B verify.py

## Repeat the manuscript build

Use Python 3.11 or newer, LuaLaTeX, the LaTeX packages listed in the manuscript preamble (including xurl and PGF/TikZ), and the default Latin Modern fonts. The author build used LuaHBTeX 1.24.0, TeX Live 2026. It fixes the source timestamp at 00:00 UTC on 5 December 2026. A different TeX distribution or font revision can change the PDF bytes. The source draws the two memory-fit plots. The provider trace figure, five earlier vector plots and the original Nous title-page image are in the sibling graphics directory.

    python3 -B verify.py --build

This command stages only the TeX, build driver and figure assets in a temporary directory, compiles three times to resolve references, and compares the result with the delivered PDF. To edit the paper, use a working copy of this package and run the following command there. It writes the new PDF and build receipt in that copy.

    python3 manuscript/build.py

## Reproduce the compact scientific checks

    python3 -B verify.py --numbers

The cutoff analysis recomputes the three odd examples, compares both sides of each of 3,935 cutoff levels below or at the specified input limit, and reconstructs the pointwise fallback counts. The float results reflect the host's implementation of the arithmetic expression. The memory analysis rereads the two recorded Iowa time series, verifies their digests and repeats the fit and its sensitivity checks. Full numerical output is available separately.

    python3 -B manuscript/evidence/review_numbers.py
    python3 -B manuscript/evidence/runaway/audit_memory.py

For the Chapter 11 and 13 calculations, the following commands regenerate the tables from bundled data, then verify the endpoints around all 3,935 levels using integer arithmetic. The first command also reports the measured paging interval. The integer check is independent of the host's logarithm library. The stress comparison involving the host expression can vary with that library. The verifier compares the integer counts and generated interval CSV exactly.

    python3 -B manuscript/evidence/cutoff-and-paging/check.py --intervals intervals.csv
    python3 -B manuscript/evidence/cutoff-and-paging/check_intervals.py manuscript/evidence/transition-map.csv intervals.csv

To repeat the small proof-export experiment, supply the locations of the pinned checker binaries from Lean 4.36.0. If they are on your PATH, use the command below. It scans the requested theorem names and proof fields in each fixture, runs both checkers, and compares all six exits with the archived receipt. It also requires the affirmative message for each successful verdict. The worked examples and the new replay output are in [omission](manuscript/evidence/omission/). The intended outcomes are paired acceptance for the complete fixture and for the prefix containing just the first theorem, then exit codes 1 and 3 for the malformed tail. The following command checks the archived measurements, replays the three omission fixtures and rebuilds the PDF. To rerun both kernels on all Chapter 16 exports or to regenerate the streams, use the separate commands in the exporter reproduction instructions.

    python3 -B verify.py --numbers --build --lean "$(command -v leanchecker)" --con-ron "$(command -v con-ron)"

## Locate the evidence

- [EVIDENCE.csv](EVIDENCE.csv) binds the indexed evidence files to their exact Git commit, path, digest and public permalink. The six historical inventories named in the manuscript are under [historical](manuscript/evidence/historical/). Their section references describe the earlier editions.
- [LINK-CHECK.csv](LINK-CHECK.csv) retains the exporter edition’s checks of its destinations and the pinned file index, public HTTP responses, and Git objects verified from the local frozen checkout where applicable. HTTP success establishes reachability at the check date. It does not validate the mathematics or confer a checker verdict.
- The earlier 160-page cutoff and paging edition is on the [FM-06 research branch at its recorded commit](https://github.com/nousentllc/riemann-hypothesis/commit/d76e4577a3d58bfd85e9f872e201e3de100c9a1a). Its PDF SHA-256 is 69f5418176569eeea8e487ebb64a7e6ced822938017b7037cd7d024cf28ff040. The public ZIP SHA-256 is 0d07498fa349137dde4d7416a67db19f1d3e6a0a0e07416db483ccae54b5d7be.
- The 158-page local editorial review was preserved. Its PDF SHA-256 is 0eca55bd6b3b8c4ae56b339f7ad65f1204ce18eba04ebe795d799861c5da09fd and its ZIP SHA-256 is 422ad1d5c3efc5b93a57c5577340ac82751eab052efa9b8c0bce97b2c3dbdca3.
- [The earlier publication](https://doi.org/10.5281/zenodo.24862574) identifies the deposited legacy edition. Its PDF SHA-256 is fdd330ae064d9f62e411f5402a6e152169c42574c17a495abf79a3c90dab0e9a, its TeX SHA-256 is cdb4a64580dbeeb68aaa90df7beb7c65fa44a3360f644bb12d7e5ac9368e6012, and its ZIP SHA-256 is d2c26b067623c6ff0b5c2623e282d9f09fc00e1cebde474c8f0d799a7a8f880a.
- [Frozen FM-06 research directory](https://github.com/nousentllc/riemann-hypothesis/tree/e6e55f29e46ad42bc6a61d632184b71f22ecfc92/research/uriel/experiments/fm06-dirichlet-grh) contains the historical experiment drivers, proof sources, chapter-specific records and large-run instructions. Historical data and scripts retained here preserve their original schema and time of observation.

The large proof streams, full provider checkout, installed toolchain and binaries are external prerequisites for a full proof replay. The compact author checks above need none of those large proof streams. The provider and discharged Bach–Miller pair retain their source-built con-ron verdicts. The two-artifact primality argument and the linked candidate retain the distinct statuses described in the Chapter 16 composition table. This edition reruns the compact checks and preserves the existing large-run evidence.
