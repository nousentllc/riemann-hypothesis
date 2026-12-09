# Reproducing FM-06

For the current paper, begin with the [v8 manuscript and its reproducibility package](../reports/README.md). The package contains the evidence referenced in the paper and the instructions for rebuilding its source materials.

Choose the route that matches your question:

| Goal | Where to start |
| --- | --- |
| Explore the mathematical examples | [Bounded witness lifting](../records/witness-lifting/README.md) and [subgroup record computations](../records/subgroup-record-history/README.md) |
| Rebuild finite certificates | The source instructions below |
| Replay the discharged Bach and Miller bounds and the terminating primality reference | [Joint Lean 4.35 replay](../records/shorter-provider-replay/README.md) |
| Inspect earlier independent proof checks | [Conditional Bach and Miller replay](../records/conditional-challenge-final/README.md) and [export matrix](export-matrix.csv) |
| Investigate large-export resource use | [Joint 25-declaration replay](../linux-bounded-results/joint-25/README.md) and [full-provider measurements](../linux-bounded-results/full-provider/README.md) |
| Reproduce an earlier manuscript | [Legacy Reports](../reports/Legacy%20Reports/README.md) |
| Resume the later Bach–Huelsbergen certification and W06 candidates | [Unified handoff](../handoff/README.md) · [Campaign reproduction guide](../bach-huelsbergen/REPRODUCIBILITY.md) |
| Recompute the subgroup record and cutoff surveys or run the exporter fixture | [Three Verifiable Corrections](../reports/supplements/verifiable-corrections/README.md) |
| Check the null-frame cost and coverage examples | [The Change of Directions](../reports/supplements/null-frame-lemma/README.md) |

The [historical replay notes](HISTORICAL-REPLAY.md) retain the previous edition-specific paths and context.

Start in the experiment directory. Python 3.11 or later runs the numerical controls and the certificate drivers. `shasum -a 256 -c SHA256SUMS` verifies the distributed files.

## Inputs for the historical finite-certification route (Lean 4.36)

For the completed integrated Lean 4.35 route, use the [shorter-provider reproduction guide](../records/shorter-provider-replay/README.md) and its pinned integrated replay package. Do not substitute the older toolchain for the final replay.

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
