# FM-06 W04/W06: prime-order extension, 9 December 2026

**Status: bounded extension completed; full 10^11 all-order target and Lean kernel verification remain open.**

This archive preserves the predecessor W03–W05 ZIP, and separates exact finite computations from draft formal proofs. No repository, release or correspondence has been changed.

## Current admissible result

- Inherited all-order baseline through 10,000,000,000: 21 strict records, maximum 139. The predecessor's odd-order exclusion used cutoff 127, so also excludes any odd-order obstruction through 139 in that domain.
- Fresh contiguous cutoff-139 odd-order exclusion: 10,000,000,001 through 12,200,000,000, inclusive. No odd-order minimal obstruction was found. The quadratic search has no qualifying cost below 37,764,610,555. Therefore the same 21-record sequence is certified through 12,200,000,000.
- Fresh disjoint upper-end check: 99,980,000,001 through 100,000,000,000. Zero odd-order minimal obstructions in that interval, but **not** an all-order result for every modulus there: a smaller unsearched obstruction cost might divide one of these moduli.
- Whole extension computation: 2,220,000,000 tested-or-eliminated minimal-modulus candidates; 2,220 coverage blocks, zero failures, 2,151,177,366 prime-order rank tests. All coverage counters reconcile.
- Missing interval: 12,200,000,001 through 99,980,000,000, inclusive; 87,780,000,000 candidates. The 88 shards in `shard-plan.csv` partition it exactly.
- Fresh quadratic enumeration at cap 100,000,000,000 and cutoff 139: 9 primitive characters and 11 distinct multiples of their costs. All 11 thresholds agree between cyclic-coordinate HNF and primary-rank computations. The provisional *quadratic-class* record candidates (37,764,610,555;149), (48,194,014,340;157), (83,441,524,724;167) are not certified global strict records. The full values at these particular moduli are established computationally.

## Contents and reproduction

- `Report.pdf`, `Report.tex`: research checkpoint and proof audit.
- `code/odd_harmonic.cpp`: bounded-memory exact verifier, cutoff 139 by default. No floating-point decisions enter the tests.
- `code/harmonic_factorization_controls.cpp`, `code/recheck_controls.py`: 6,492 factorization comparisons; positive-control comparison to the parent cutoff-7 run.
- `code/quadratic_conductor.cpp`, `code/recheck_quadratic139.py`: full quadratic search and independent pointwise check.
- `receipts/extension-summary.json`: authoritative scope of this run; `quadratic139-endpoint-table.csv` includes all 11 values. Ancillary decimal columns are high-precision rounded evaluations, not independently interval-certified in this extension.
- `inputs/`: frozen predecessor ZIP (hash verified) and positive control.
- `lean/`: **unelaborated proof candidates**, pinned Lake configuration and check script. `receipts/lean-build.status` is 127 because Lake was not installed. There is no kernel verdict or checked axiom inventory. Do not cite these drafts as proved Lean theorems.

Run `sha256sum -c SHA256SUMS` in this directory. With GCC/C++17, Python 3 and SymPy available, `./reproduce.sh` runs the fresh quadratic search, local HNF checks, factorization controls, positive control and two 20-million range pilots in a new temporary directory. `./reproduce.sh recorded-extension` additionally repeats the 180-million and two billion-candidate blocks. The fresh output logs and CSVs may differ in timing, ordering and hashes; numerical results and coverage must agree. `python code/validate_extension.py` reconciles the **packaged** receipts.

## Resume full all-order search

Use a fresh output directory. Each shard is bounded, uses about 0.3 GB peak RSS in the measured four-thread local runs (a larger bound at other configurations is possible), and writes its own source, executable and receipt digests:

```sh
./run_shard.sh missing-001 /path/to/output 4
```

Run the other 87 shards in a suitable authorized environment. Do not oversubscribe available cores or memory. `run_shard.sh` refuses to overwrite existing CSV/log/status files. After collecting completed shards in one directory, run:

```sh
python code/validate_extension.py --extra-dir /path/to/output --require-full
```

The validator rejects gaps, overlaps, failed runs, source/receipt digest mismatches and row/log counter mismatches. Only after all odd-order minimal-cost intervals have passed can the quadratic candidates be promoted to global records through the cap. A nonzero obstruction must be investigated; never discard it to get a green result. Based on the two observed 1-billion blocks, the remaining scan is on the order of 2.1 hours on the same four-thread host, not a claim of future runtime or a running background job. Higher ranges and environments may differ.

## Lean

On an environment with the pinned Lean/Mathlib toolchain available, execute `lean/check.sh`. This deliberately stops if Lake is missing. `#print axioms` targets are in both source files. The draft proof uses Mathlib's annihilator anti-isomorphism and `orderOf_pow_orderOf_div`, and then the primitive conductor/change-level API. Inspect any elaboration errors and all axiom readbacks before calling any result formal. The conductor-shape proof and global computational certificate bridge remain additional formalization obligations. The local integer computations are not Lean kernel proofs.

## Limitations

The two complete billion-candidate blocks are fresh exact computations, not an external team's independent replication. The current environment did not provide a Lean compiler, an authenticated remote execution service, or a usable toolchain download. API model calls were not substituted for computation. Historical priority is not asserted; the mathematical foundation is the standard character criterion, finite abelian duality and classical conductor theory. This is a research checkpoint, not a submission-ready paper asserting the 100-billion global record bound.
