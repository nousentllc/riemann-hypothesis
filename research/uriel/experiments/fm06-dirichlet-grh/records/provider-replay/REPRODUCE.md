# Reproducing the Dirichlet provider study

This study follows the pinned provider proof behind the LLS Dirichlet nonvanishing premise. The baseline input recovery, LLS build and class-number steps are documented in the [original provider reproduction guide](../remaining/provider-interface/REPRODUCE.md). The larger-host route below is a prospective procedure. The bounded run has its own terminal receipts.

## Inputs

Use the exact repositories, primary source archive, cache manifest and compiled dependencies specified in the original guide. Its scratch names map to this edition as follows. Under the directory passed as `previous`, expose the original guide's `graph` as `w02-graph`, `cache-inputs` as `w02-inputs`, `premise` as `w02-build`, `class-import` as `w02-class` and the completed, **post-LLS-build** four-input `probe-conclusion` as `w02-wrapper-postbuild`. Copy the byte-identical codeload `provider-source.tar.gz` into `w02-inputs`. A symlink for each of these directories suffices. The existing directory names have been retained so older receipts still resolve.

Set `code` to this study directory, `bin` to the pinned Lean installation's bin directory, `provider` to its Git checkout, `lls` to the pinned compiled LLS checkout, `records` to the track's records directory, and `work` to a fresh writable directory. Use absolute paths, bash and Python 3.11 or newer. The bounded study intentionally enforces the recorded Darwin arm64 compiler and leantar hashes. The full-host driver accepts a platform-specific build at the same Lean commit and records its executable hashes. All network access in the bounded scripts downloads public immutable archives and validates their SHA-256. For an offline run, populate `work/archives` in advance and omit `--fetch`.

```bash
set -euo pipefail
mkdir -p "$work"
inputs="$previous/w02-inputs"
headers="$previous/w02-graph/import-headers.jsonl"
base=(--work "$work" --inputs "$inputs")
build=(--work "$work" --previous "$previous" --lls "$lls" --bin "$bin")
python3 -B "$code/provider_restore.py" plan "${base[@]}" --headers "$headers"
python3 -B "$code/provider_restore.py" restore "${base[@]}" --bin "$bin" --fetch
firstfile=bc6afbafefef1c67
first=EveryCharacterOfLiteratureOfVWin
"$bin/lean" --run "$code/ReadModule.lean" \
  "$work/objects/$firstfile/lib/$first.olean" > "$work/first-constants.jsonl"
python3 -B "$code/locate_frontier.py" "${base[@]}" --headers "$headers"
python3 -B "$code/select_cases.py" --work "$work" --headers "$headers" --limit 500
for list in first-child-modules modules-500
do
  python3 -B "$code/provider_restore.py" restore "${base[@]}" --bin "$bin" \
    --list "$work/$list.json" --fetch
done
cp "$code/ReadModule.lean" "$work/ReadModule.lean"
python3 -B "$code/verify_branch_owners.py" "${base[@]}" --repo "$provider" \
  --headers "$headers" --bin "$bin"
python3 -B "$code/replay_branches.py" "${build[@]}" --records "$records" --family 500
python3 -B "$code/rebuild_two_owners.py" "${build[@]}"
python3 -B "$code/compare_rebuilt_terms.py" --work "$work" --bin "$bin"
python3 -B "$code/rebuild_two_owners.py" "${build[@]}" --module-root . \
  --build source-build-reporoot --output source-build-reporoot.json
python3 -B "$code/summarize_source_controls.py" --work "$work"
python3 -B "$code/replay_branches.py" "${build[@]}" --records "$records" --family fresh-two
python3 -B "$code/verify_final_streams.py" --work "$work" --bin "$bin" --toolchain "$records/analytic/toolchain.json"
python3 -B "$code/probe_imports.py" "${build[@]}" --rounds 2 --label whole-child \
  --preload "$work/first-child-modules.json" --fetch
python3 -B "$code/advance_wrapper.py" "${build[@]}" --label advance-online --fetch
python3 -B "$code/advance_wrapper.py" "${build[@]}" --from-result "$work/probe/advance-online/result.json" \
  --label representation-branch --max-new 6000 --rounds 1 --jobs 10 --fetch
python3 -B "$code/advance_wrapper.py" "${build[@]}" --from-result "$work/probe/representation-branch/result.json" \
  --label source-order-prefix --max-new 4000 --prefix-budget 4000 --rounds 1 --jobs 8 --fetch
python3 -B "$code/advance_wrapper.py" "${build[@]}" --from-result "$work/probe/source-order-prefix/result.json" \
  --label semiabelian-extension --max-new 4744 --rounds 1 --jobs 4 --fetch
python3 -B "$code/advance_wrapper.py" "${build[@]}" --from-result "$work/probe/semiabelian-extension/result.json" \
  --label vanishing-frontier --max-new 1000 --rounds 3 --jobs 6 --fetch
```

The owner audit extracts fresh copies of the source owners' object parts. It checks source blob identity and reads stored body references before claiming an owner. The export scanner resolves each serialized name to a theorem or definition, checks its type/value ID, compares the axiom union with the readbacks and hashes the stream. Checker logs and measured exit status are separate evidence. Preserve every terminal verdict, including a decline. SHA-256 for compressed archives and source files is portable. Rebuilt exports, proof IDs, elapsed time and maximum resident memory may differ with the host, exact tool build or default settings. In particular, two names in the target list denote propositions defined in the provider. Checking their bodies establishes that these definitions are well typed.

The final driver handles both the released-cache and source-built cases. The original 25-root run resumed from a successful compiler readback after its log parser was repaired for apostrophes in Lean names. Later driver revisions also retain both independent checker dispositions when a tool declines. These changes affect orchestration and the fields in the result receipt. The exact imported harness, ordered roots, commands, output byte counts, stream digests and checker logs identify the measured runs. Preliminary timing and option-parsing failures are recorded in `evidence/preliminary-controls.json`.

## Checking the requested proof names

The target-coverage control can be run independently with the four pinned executables.

```bash
python3 -B "$code/check_export_coverage.py" --bin "$bin" \
  --toolchain "$records/analytic/toolchain.json" --out "$work/coverage-test"
```

Use a new output directory. The driver compiles two small theorems and exports both, then retains the exact prefix through the first proof and makes a second copy that ends within the final record. It runs the two kernels on all three files and checks for the originally requested names. The bytes, terminal logs and statuses are under `evidence/coverage-control` in the research edition.

## Storage control on Darwin

```bash
python3 -B "$code/estimate_storage.py" --work "$work"
python3 -B "$code/replay_branches.py" "${build[@]}" --records "$records" --family child
ctrl="$work/compression-control"
mkdir -p "$ctrl/mounted-child"
hdiutil create -srcfolder "$work/runs/child/lib" -fs HFSX -format ULFO \
  -volname FM06Child "$ctrl/child-readonly.dmg"
hdiutil attach -readonly -nobrowse -mountpoint "$ctrl/mounted-child" \
  -plist "$ctrl/child-readonly.dmg" > "$ctrl/attach.plist"
python3 -B "$code/disk_image_control.py" "${build[@]}"
hdiutil detach "$ctrl/mounted-child"
```

Compare the sample names, source stratum counts, measured archive/Lean file lengths and sums separately from the image file's digest. A separately created HFS image can contain different filesystem metadata. The control compares all input file bytes across the actual mount, then runs the identical stock Lean import with each representation. The file-size estimators describe the complete `Main` population under an explicit hash-sampling model. Per-file compressed totals omit filesystem and export overhead. The native mounted control measures a single complete import dependency branch.

## Transparent storage for the next original wrapper import

Run the following after the vanishing-frontier probe and the storage survey. The plan records the uncached import set, current free space and a source-size-stratified storage projection.

```bash
python3 -B "$code/plan_wrapper_storage.py" --work "$work" --previous "$previous" \
  --probe "$work/probe/vanishing-frontier/result.json" --list "$work/join-modules.json" \
  --out "$work/join-storage-projection.json"
python3 -B "$code/restore_compact.py" "${base[@]}" --bin "$bin" --list "$work/join-modules.json" \
  --out "$work/compression-control/join-frontier" --jobs 6 --fetch
python3 -B "$code/advance_wrapper.py" "${build[@]}" --from-result "$work/probe/vanishing-frontier/result.json" \
  --label join-compact --max-new 8256 --rounds 1 --jobs 4
python3 -B "$code/compare_wrapper_storage.py" "${build[@]}" \
  --out "$work/probe/join-storage-comparison"
```

The compact restore uses macOS and an APFS destination supporting compression. Expanded and installed file sets, lengths and SHA-256 digests must match before installation. A successful copy process alone cannot certify the bytes. Elsewhere, the ordinary restore procedure accepts the same module list. Allocated blocks, compression flags and the number of previously cached modules depend on the host.

The matched wrapper run requires room for a plain copy of each compressed object in the loaded search directory. Ordinary files are hard-linked. It runs identical inputs first in the expanded representation and then on the compact directory, preserving each process status and any missing-module diagnostic. The earlier compact attempt ended with a bus error before its original driver wrote a terminal receipt. The revised driver retains unclassified process stops.

To continue from the expanded run, use its recorded search directory. The driver checks the previous module inventory and every recorded Lean object digest before replaying the diagnostic and adding the requested dependency closure. Cache downloads use the pinned manifest. Extraction takes place in a private temporary directory before the verified files enter the shared object store.

```bash
python3 -B "$code/advance_wrapper.py" "${build[@]}" --from-result "$work/probe/join-storage-comparison/expanded-continuation.json" \
  --base-library "$work/probe/join-storage-comparison/expanded-lib" --label volume-expanded \
  --max-new 2448 --rounds 1 --jobs 4 --fetch
```

## Full provider and original consumer on a larger existing host

Use an isolated checkout at the exact provider commit and the exact LLS checkout. Build both on Lean 4.36.0. The published, content-addressed provider cache matches the pinned source tree. Inspect and verify the immutable manifest as above before restoring the cache. On the provider checkout, the pinned upstream `scripts/ci-cache-get.py --project .` and stock `lake build --no-build Main` provide the cache and build checks. Inspect the cache input fingerprint and object hashes at this pin. Stock checking of a consumer object alone is insufficient for its imported statements. The corresponding proof stream must reach both checkers.

Run the following stages sequentially in distinct empty output directories. The final command requires the W03 library roots from the [finite reproduction](../remaining/REPRODUCTION.md), including the compiled `RemainingConsumers` module. Repeat `--w03-path` for each such root. The final driver records exit status and error/output digest for each program and retains the raw logs. Independently inspect the named term types, serialized bodies and full axiom lists. The original wrapper calls the upstream conditionals with fifteen native-computation axioms in their finite part. The separately named W03 bridge calls the native-free conditional functions. Any additional provider axioms must be read from the actual export.

```bash
full=(--bin "$bin" --provider "$provider" --lls "$lls")
python3 -B "$code/large_host.py" "${full[@]}" --stage provider --out "$scratch/provider-export"
python3 -B "$code/large_host.py" "${full[@]}" --stage original --out "$scratch/original-export"
python3 -B "$code/large_host.py" "${full[@]}" --stage cleaned \
  "${w03_roots[@]}" --out "$scratch/cleaned-export"
```

Here `w03_roots` is a bash array of option/value pairs, e.g. `(--w03-path "$consumer_build" --w03-path "$certificate_build")`, expanded to contain the roots actually used for the original W03 reproduction. Full-sized runs of this driver remain prospective. Consult the pinned provider's `verification/NOTES.md` for the historical comparator runs, tool-specific limitations and alternative independent checker. An additional Nanoda run can document the outcome if verified con-ron declines a construct. The requested con-ron verdict remains separately reported.

## Provenance and rights

The [baseline source and license map](../baseline/evidence/license-map.json) covers LLS and its dependencies. This edition supplies our experiment drivers, selected names, observations, object identities and original analysis. Acquire upstream sources and proof objects from their pinned owners. The branch export and mounted cache are regenerated locally. Prior art and formal statements remain attributed to their original authors.

## Bounded verifier runs after the workstation restart

Two original stock export attempts left identical 2,417,868,800-byte files. Each ends inside a record. Neither received a terminal checker verdict. The independent copy below selects a shorter prefix ending exactly after the third requested declaration. Both checkers receive that same immutable prefix. The original and the shorter files have different scopes and hashes.

To regenerate the input from the original compiled harness, use the exact 25 names and their order from `branches-500.json` with the original `leanexport BranchReadback -- …` command. After an export has written at least 2,417,868,800 bytes, copy those first bytes to `$work/runs/500/branches.paused-20261202T1327.ndjson` under a fresh work directory. Compare SHA-256 with the recorded `90ed2717562196f6d13202be60974c360eaeaa05fe6aee725ea89fcc8e66a911`. Copy the complete named-record inventory to `$work/interrupted-index.json` from `evidence/interrupted-index.json`. The extraction program also reads the original 25-name readback log and checks the exact compiler and verifier binaries against the toolchain record.

```bash
python3 -B "$code/replay_saved_roots.py" --work "$work" --bin "$bin" \
  --toolchain "$records/analytic/toolchain.json" --count 3
python3 -B "$code/replay_provider_groups.py" "${build[@]}" --records "$records" --plan-only
python3 -B "$code/replay_provider_groups.py" "${build[@]}" --records "$records"
```

The frozen schedule places the other 22 names into ten disjoint groups of at most three roots and at most 500 project-source imports each. Source-import counts exclude the shared Mathlib stack. The grouping prefers earlier groups with the largest overlap in provider imports. Each group builds a stock Lean readback file, exports its selected terms, checks the expected root names and kinds, and runs Lean and verified con-ron sequentially. A smaller group can be rerun directly with its recorded family name. The record-only audit lists the named roots for which both terminal verifier receipts exist. Counts of declarations in different streams overlap.
