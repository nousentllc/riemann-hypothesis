# The Finite Proof and the Open Premise

**Proof, Computation and Independent Replay Edition · 169 pages · 5 December 2026**

The proof of the unit-subgroup bound and a separately verified implication together establish that the terminating Lean Miller reference returns true exactly for primes on every natural input. Their common bound was compared against a Mathlib specification. The linked 62,119,065,622-byte candidate awaits a full kernel verdict. [Proof-object index](PROOF-OBJECTS.csv) · [Chapter and page guide](SECTION-GUIDE.csv)

## 1. Replay a shipped proof

Use Python 3.11 or later. From the extracted ZIP root, check the distributed bytes and analyze the archived conditional, discharged and trace receipts. Then run the exporter comparison with your absolute Lean 4.36.0 binary directory. The recorded compiler commit is `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The binary directory must contain both `leanchecker` and `con-ron`.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B replay_primary.py
python3 -B manuscript/evidence/exporter-fidelity/reproduce.py --lean-bin "$FM06_LEAN_BIN"
```

On systems with GNU coreutils, `sha256sum -c SHA256SUMS` checks the same manifest. The exporter command runs both kernels on 26 packaged outputs (18 distinct byte streams). It also checks the field comparisons. [Measured results](receipts/exporter.json) · [Exporter instructions and source regeneration](manuscript/evidence/exporter-fidelity/README.md)

## 2. Build a finite proof from source

[Modulus-eight source guide](modulus-eight/README.md) walks through the generators 3 and 5, the proof of the original scheduled block, and the exported soundness theorem. The reader’s setup helper recovers LLS and its 13 dependency commits, including the original Ankeny and Miller revisions from their alternate public Git location. A fresh public source acquisition and a second pin check both completed. Lean elaboration, export and both independent replays in this edition used a prepared, pinned Darwin build cache. A clean Linux compilation of this example is a separate reproduction. [Fresh proof-body and axiom inventory](receipts/block-eight-inventory.json) · [Both checker receipts](receipts/modulus-eight/)

## 3. Reproduce a full-provider investigation

Begin with the [eight proof objects](PROOF-OBJECTS.csv) and choose the root and checker mode before building. The [Iowa export, preservation and checker record](manuscript/evidence/historical/Iowa-evidence.json) describes the 61,614,167,571-byte provider, its 132.40 GiB peak exporter RSS and the accepted source build of con-ron. The discharged two-root stream and the linked all-input candidate have distinct identities. Their proof streams exceed the size of this package. The [provider source and replay records](https://github.com/nousentllc/riemann-hypothesis/tree/a8bf5cd2a4b4abc7b3eb8e06057f50113e34c371/research/uriel/experiments/fm06-dirichlet-grh/records/provider-replay) and [full Linux experiments](https://github.com/nousentllc/riemann-hypothesis/tree/a8bf5cd2a4b4abc7b3eb8e06057f50113e34c371/research/uriel/experiments/fm06-dirichlet-grh/linux-bounded-results) give the acquisition and build procedures. Check the requested roots, proof bodies, axiom inventory and stream digest before interpreting a terminal result. The named-call experiment and the stock-memory measurements remain available in the [trace study](https://github.com/nousentllc/riemann-hypothesis/tree/a8bf5cd2a4b4abc7b3eb8e06057f50113e34c371/research/uriel/experiments/fm06-dirichlet-grh/records/provider-declaration-logging/expanded-edition). The 344.34 GiB resident-plus-swapped observation belongs to the discharged pair. It does not give a guaranteed hardware size.

## Reproduce the cutoff and fallback measurements

```sh
python3 -B manuscript/evidence/check_cutoff_verdicts.py manuscript/evidence/unlimited-survey.stdout --oracle
python3 -B manuscript/evidence/review_numbers.py
python3 -B manuscript/evidence/runaway/audit_memory.py
```

The first command used Darwin arm64, Python 3.13.2 and SymPy 1.13.3. Omit `--oracle` to use only the standard library. Local floating-point library results can vary. The archived survey contains 7,854 distinct inputs. Of the 1,726 changed endpoints on the recorded host, 874 belonged to even inputs, 811 to odd inputs rejected at base two, and 41 to odd inputs accepted by both schedules. SymPy agreed in all 1,726 cases. These are transition neighbors. The integer-enclosure count of 4,185,541 in Chapter 13 concerns a different rounding operation evaluated over its full stated domain. [Numeric output](receipts/cutoffs.json)

## Rebuild the manuscript

Run `python3 -B manuscript/build.py --verify-copy` from the extracted ZIP root with LuaLaTeX, the fonts, and the packages declared in the TeX preamble installed. The edition was built with LuaHBTeX 1.24.0 (TeX Live 2026); the command builds twice from separate source directories and compares the outputs. The artwork is in the sibling directory expected by the TeX. [Build receipt](manuscript/build-receipt.json)

## Editions and scope

This Git edition contains the primary paper’s source, build inputs and reproducibility evidence. The previous **168-page Zenodo v2** has its own DOI and a 187-file main-paper archive (SHA-256 `709dae9abfb1a03de89208e804a7b97cbc25747ac69822d97d5a2c8518424eca`). The **historical 229-file Git package** includes both Bach companions (SHA-256 `bcf875124dc3f0ca5f31efa2b72aa9137024125f5de064675a27ab722dd260d2`). Both historical packages remain accessible. This primary supplement points to those companion notes on Git. [Zenodo v2](https://doi.org/10.5281/zenodo.24884548) · [Historical Git package and two companion notes](https://github.com/nousentllc/riemann-hypothesis/tree/a8bf5cd2a4b4abc7b3eb8e06057f50113e34c371/research/uriel/experiments/fm06-dirichlet-grh/reports/connected-edition-table1-review) · [52 earlier export receipts](https://github.com/nousentllc/riemann-hypothesis/tree/a8bf5cd2a4b4abc7b3eb8e06057f50113e34c371/research/uriel/experiments/fm06-dirichlet-grh/reproduction/export-matrix.csv)

