# Reproducing the FM-06 results

[Current 171-page manuscript and reproducibility package](../reports/README.md)

**Archived 169-page edition.** [169-page PDF](../reports/Legacy%20Reports/connected-edition-proof-and-replay/edition/manuscript/FM06-The-Finite-Proof-and-the-Open-Premise-Proof-and-Replay.pdf) · [Editable TeX](../reports/Legacy%20Reports/connected-edition-proof-and-replay/edition/manuscript/FM06-The-Finite-Proof-and-the-Open-Premise-Proof-and-Replay.tex) · [217-file main-paper ZIP](../reports/Legacy%20Reports/connected-edition-proof-and-replay/FM06-Proof-and-Replay-Reproducibility.zip) · [Proof objects and checker outcomes](../reports/Legacy%20Reports/connected-edition-proof-and-replay/edition/PROOF-OBJECTS.csv) · [Reader guide](../reports/Legacy%20Reports/connected-edition-proof-and-replay/edition/README.md)

With a Lean 4.36.0 binary directory, [replay the shipped exporter proofs](../reports/Legacy%20Reports/connected-edition-proof-and-replay/edition/manuscript/evidence/exporter-fidelity/README.md). To [build the modulus-eight proof](../reports/Legacy%20Reports/connected-edition-proof-and-replay/edition/modulus-eight/README.md), use its fresh source-setup helper and check the three proof-bearing roots. For a full Iowa stream, use the third route in the [resource and replay guide](../reports/Legacy%20Reports/connected-edition-proof-and-replay/edition/README.md). The historical matrix below covers 52 earlier exports. The new object index links later evidence to its exact checker mode.

[Archived Zenodo v2, 168 pages and 187-file main-paper ZIP](https://doi.org/10.5281/zenodo.24884548) · [Historical 229-file Git ZIP including both Bach notes](../reports/Legacy%20Reports/connected-edition-table1-review/FM06-Table-1-Review-Reproducibility.zip)

For the archived 168-page Git edition, download the [229-file reproducibility ZIP](../reports/Legacy%20Reports/connected-edition-table1-review/FM06-Table-1-Review-Reproducibility.zip). The [edition guide](../reports/Legacy%20Reports/connected-edition-table1-review/edition/README.md) gives separate commands for the table comparison, the archived checker measurements and the document rebuild.

The [completed conditional Mathlib comparison](../records/conditional-challenge-final/README.md) identifies a later export than the historical direct-checker matrix. Reproduce the [witness-lifting examples](../records/witness-lifting/README.md), inspect the [one-million subgroup sweep](../records/subgroup-record-history/README.md), or rebuild the [reviewed 46-page declaration trace](../records/provider-declaration-logging/expanded-edition/README.md). The [empty-suffix recovery receipt](../records/integration/empty-suffix-recovery.json) measures recovery of the 62,113,469,673-byte base by itself. The linked primality candidate has its own nonempty suffix, digest, and [checker results](../reports/Legacy%20Reports/connected-edition-closed-primality/replay/receipts/outcomes.json).


Start in the experiment directory. Python 3.11 or later runs the numerical controls and the certificate drivers. `shasum -a 256 -c SHA256SUMS` verifies the distributed files.

## Inputs

Use LLS revision `649ccd812871bba1c41e7a9783ac267d4bdce574` and the Lean 4.36.0 Darwin arm64 distribution with `lean`, `leanexport`, `leanchecker` and `con-ron`. Set `FM06_BIN` to its absolute `bin` directory and `FM06_LLS_CHECKOUT` to the absolute path of a disposable checkout built with that toolchain.

The original Lake URLs for Ankeny and Miller returned 404. Obtain their exact commits from the public `senamakel/conjectures-lean` repository and place them in `.lake/packages/Ankeny` and `.lake/packages/Miller` with the original manifest origins. The baseline `setup_build.py` records the procedure. The other packages use the exact manifest pins. The baseline ran `lake build LLS.Bach2.Main2 Miller.Test` in the LLS checkout. [Acquisition pins, URLs and hashes](input-archives.json) · [Dependency licenses](../records/baseline/evidence/dependency-license-manifest.json) · [Checker binary hashes](../records/analytic/toolchain.json)

## Certificate replay

Run the certificate drivers in research order. Each output directory below must be fresh. Exporter and checker invocations are part of the drivers.

```sh
FM06_CHUNK12_BUILD=/tmp/fm06-public-12
FM06_CHUNK14_BUILD=/tmp/fm06-public-14
FM06_CHUNK13_BUILD=/tmp/fm06-public-13

python3 records/uniform/replay_chunk.py --bin "$FM06_BIN" --lls "$FM06_LLS_CHECKOUT" \
  --work "$FM06_CHUNK12_BUILD"
python3 records/dyadic/replay.py --bin "$FM06_BIN" --lls "$FM06_LLS_CHECKOUT" \
  --records records --work "$FM06_CHUNK14_BUILD" --chunk12 "$FM06_CHUNK12_BUILD"
python3 records/chunk13/replay.py --bin "$FM06_BIN" --lls "$FM06_LLS_CHECKOUT" \
  --records records --work "$FM06_CHUNK13_BUILD" --prior12 "$FM06_CHUNK12_BUILD" \
  --prior14 "$FM06_CHUNK14_BUILD"
python3 records/chunk11/replay.py --bin "$FM06_BIN" --lls "$FM06_LLS_CHECKOUT" \
  --records records --prior12 "$FM06_CHUNK12_BUILD" --prior13 "$FM06_CHUNK13_BUILD" \
  --prior14 "$FM06_CHUNK14_BUILD" --work /tmp/fm06-public-11 --workers 2
```

The `--regenerate-only` mode in the chunk 11, 13 and 14 drivers stops after source and numerical comparisons. See each driver’s milestone report for measured resources, available options and checker expectations. The [symbolic and numerical baseline controls](check_controls.py) accept a previously prepared directory of pinned sources. The portable primality comparison can run directly in a copy of `records/baseline` with its `logs` directory present.

```sh
python3 reproduction/check_controls.py --sources "$FM06_PRIVATE_SOURCES" --out /tmp/fm06-public-controls
```

## Chunks 4–10

After the preceding runs, use the same absolute paths to stage the two additions. Use separate fresh output directories.

```sh
FM06_CHUNK11_BUILD=/tmp/fm06-public-11
FM06_LOWER_BUILD=/tmp/fm06-public-lower
python3 records/lower/replay_lower.py --bin "$FM06_BIN" --lls "$FM06_LLS_CHECKOUT" \
  --prior11 "$FM06_CHUNK11_BUILD" --prior12 "$FM06_CHUNK12_BUILD" \
  --prior13 "$FM06_CHUNK13_BUILD" --prior14 "$FM06_CHUNK14_BUILD" \
  --work "$FM06_LOWER_BUILD"
python3 records/chunk4/replay_chunk4.py --bin "$FM06_BIN" --lls "$FM06_LLS_CHECKOUT" \
  --lower "$FM06_LOWER_BUILD" --prior11 "$FM06_CHUNK11_BUILD" --prior12 "$FM06_CHUNK12_BUILD" \
  --prior13 "$FM06_CHUNK13_BUILD" --prior14 "$FM06_CHUNK14_BUILD" --work /tmp/fm06-public-chunk4
```

The source drivers verify input pins and run the checkers on locally generated exports. The chunk 4 driver accepts `--order-only` to replay the proved modular-order alternatives. The [chunks 5–10 report](../records/lower/REPORT.md) and [chunk 4 report](../records/chunk4/REPORT.md) give regeneration commands and byte-level receipts.

## Close chunk 0 and audit its consequences

Use the [chunk 0 source replay](../records/chunk0/REPRODUCTION.md) to rebuild the original schedule, replay both checkers on the full closure export and measure the conditional Bach and Miller axiom change. The paired checker results for the last tranche and the full field are in [the closure receipts](../records/chunk0/evidence/twelfth-slice/). The [conditional export receipts](../records/chunk0/evidence/conditional-closure/) record Lean acceptance relative to the declared axioms and the verified con-ron refusal at chunk 1's retained native axiom.

## The three remaining original fields

The [chunks 1–3 guide](../records/remaining/REPRODUCTION.md) reproduces
the original schedules, certifies their CRT witnesses and replays the
two checkers. It also reproduces the conditional axiom substitution.

## Read the receipts

The [matrix](export-matrix.csv) records 52 historical exports by hash, size, checker disposition and observed runtime. The earlier conditional streams retain explicitly recorded native axioms. Lean accepted them relative to those axioms, and verified con-ron declined them. Both checkers accepted the latest joined conditional proof under the three standard axioms. [Joined proof receipts](../records/remaining/evidence/consumers/)

When a local export matches the historical bytes, save it as `TARGET.log` in a separate directory and use the hash-enforcing checker driver. The source drivers can independently check newly generated exports. Full transitive declaration streams are generated from the pinned dependencies and are outside this public snapshot.

```sh
python3 reproduction/check_exports.py --exports /tmp/fm06-generated-exports \
  --bin "$FM06_BIN" --out /tmp/fm06-public-export-check --target chunk11
```
