# Remaining original finite fields

The replay uses LLS revision `649ccd812871bba1c41e7a9783ac267d4bdce574`
and Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Install
the exact [dependency pins](../baseline/evidence/dependency-license-manifest.json)
first. The two Python drivers verify executable hashes. Python 3.11 or
later is required. These exact executable hashes target Darwin arm64.
The command examples use Bash. The record audit works without a Lean
installation.

```bash
python3 -B audit_remaining.py
```

The audit matches the original recurrence, the seeds and exceptions,
the measured stream hashes and the terminal verdicts. It verifies the
reported axiom delta using the same-session Lean readbacks.

## Build prerequisites

Follow the [main guide](../../reproduction/README.md) for fields 4–14
and the [chunk 0 guide](../chunk0/REPRODUCTION.md) for the compact proof.
When compiling the standard-axiom closure for chunk 0, give the compact
`Chunk0EighthComposition` precedence and retain its support directories.
The final report's combined check requires the published chunk 0
conditional consumer build as well. The field-only checks need the
`Chunk0Stage` and `Chunk0CRT` modules and that stage's dependencies.

Prepare absolute paths for the pinned Lean `bin` directory and checkout.
Use previously compiled directories for `chunk4`, `lower`, `chunk11`,
`chunk12`, `chunk13`, `chunk14`, the `Chunk0` prefix, and the final
chunk 0 stage. `frontier_build` denotes a fresh scratch directory.
In the following commands, the variables ending in `_build` hold those
absolute paths. The `lower_build` directory has `SeedLift.olean`. The
`lower_numeric_build` directory has `LowerNumeric.olean` and
`LowerUnified.olean`, and defaults to the same path. Set
`chunk4_order_build` to the output of the chunk 4 driver's
`--order-only` replay if `OrderPrimitive.olean` is in a separate
directory from the original chunk 4 schedule.

```bash
record="$(pwd)"
records="$(cd .. && pwd)"
scratch="$(mktemp -d)"
frontier_build="$scratch/frontier"
mkdir "$frontier_build"
cp "$record/frontier/"*.lean "$frontier_build/"

chunk4_order_build="${chunk4_order_build:-$chunk4_build}"
lower_numeric_build="${lower_numeric_build:-$lower_build}"
support_dirs=("$frontier_build" "$chunk0_stage_build" "$chunk4_order_build" "$chunk4_build"
    "$lower_numeric_build" "$lower_build" "$chunk11_build" "$chunk13_build"
    "$chunk14_build" "$chunk12_build" "$prefix_build")
support=()
for directory in "${support_dirs[@]}"; do
  support+=(--support "$directory")
done

raw_pins="$(cd "$lls_checkout" && "$lean_bin/lake" env printenv LEAN_PATH)"
IFS=: read -r -a pinned_dirs <<< "$raw_pins"
pinned_path=""
for directory in "${pinned_dirs[@]}"; do
  [[ "$directory" == /* ]] || directory="$lls_checkout/$directory"
  if [[ -d "$directory" ]]; then pinned_path="${pinned_path:+$pinned_path:}$directory"; fi
done
support_path="$(IFS=:; printf '%s' "${support_dirs[*]}")"
(
  cd "$frontier_build"
  export LEAN_PATH="$support_path:$pinned_path"
  "$lean_bin/lean" -o RemainingFrontier.olean RemainingFrontier.lean
  "$lean_bin/lean" -o OrderProduct.olean OrderProduct.lean
)
```

The two frontier modules have sixteen previously checked theorem types.
The current generator reuses a theorem only when the modulus, local
factor and exact list of generator residues match its declared type.

## Generate, build, and replay

```bash
python3 -B "$record/generate_remaining.py" "$records" "$record/inputs" \
  "$record/frontier" "$scratch/generated" 1 2 3
for chunk in 1 2 3; do
  cmp "$record/chunk$chunk/generation.json" "$scratch/generated/chunk$chunk/generation.json"
  python3 -B "$record/replay_remaining.py" --records "$records" --frontier "$record/frontier" \
    --build "$scratch/generated/chunk$chunk" --receipts "$scratch/field$chunk-receipts" \
    --bin "$lean_bin" --lls "$lls_checkout" "${support[@]}" --jobs "$((5 - chunk))" --conron-jobs 2
done
```

The build driver can split source elaboration and export replay with
`--build-only` followed by `--export-only`. The measured campaign
overlapped a later field build with previous proof replays. It used
four, three and two build workers, respectively, and two verified
con-ron workers on each field export. The command receipts give
the actual exporter roots, serialized axiom inventory and SHA-256.

## Recheck the local index-two control

This control uses `Chunk0EvenOrder.olean` from the prior chunk 0
even-order build. It certifies eighteen local statements and leaves
the selected full-schedule proof objects as archived.

```bash
python3 -B "$record/half_order_control.py" "$scratch/generated" "$scratch/half-order"
python3 -B "$record/replay_half_order.py" --records "$records" --frontier "$record/frontier" \
  --build "$scratch/half-order" --receipts "$scratch/half-order-receipts" \
  --bin "$lean_bin" --lls "$lls_checkout" "${support[@]}" --support "$even_order_build"
```

## Substitute into conditional Bach and Miller

The source builder substitutes the three exact field conclusions in
the already verified chunk 0 consumer. Give the complete set of chunk 0
composition directories and its consumer directory before any previous
exploratory routes. Set `chunk0_scratch` to the scratch directory used in
the [chunk 0 guide](../chunk0/REPRODUCTION.md#close-the-original-chunk-0-equality).
Set `compact_eighth_build` explicitly if the verified
`Chunk0EighthComposition.olean` is in a separate directory.

```bash
compact_eighth_build="${compact_eighth_build:-$chunk0_scratch/eighth-slice}"
compact_support=(--support "$chunk0_stage_build" --support "$chunk0_scratch/eleventh-slice"
    --support "$chunk0_scratch/dense" --support "$chunk0_scratch/tenth-slice"
    --support "$chunk0_scratch/ninth-slice" --support "$compact_eighth_build")
for directory in eighth-slice next-slice third-slice fourth-slice fifth-slice sixth-slice \
    seventh-slice frontier-32803-link even-order segment compact-low; do
  compact_support+=(--support "$chunk0_scratch/$directory")
done
python3 -B "$record/compose_consumers.py" "$records/chunk0/Chunk0Consumers.lean" "$scratch/consumers"
python3 -B "$record/replay_final_consumers.py" --records "$records" --frontier "$record/frontier" \
  --build "$scratch/consumers" --receipts "$scratch/consumer-receipts" \
  --bin "$lean_bin" --lls "$lls_checkout" \
  --support "$scratch/generated/chunk1" --support "$scratch/generated/chunk2" \
  --support "$scratch/generated/chunk3" --support "$chunk0_consumers_build" \
  "${compact_support[@]}" "${support[@]}"
```

The driver checks the original and new theorem types and axiom sets.
The explicit Dirichlet nonvanishing parameter is retained. The
combined export proves the conditional declarations directly, with
each finite field resolved in its proof body. The joined export can
take substantially longer than rechecking an individual field.

For the measured recovery, reuse the existing export, its successful
export receipt and serialized axiom inventory, and the four tool
fingerprints in the environment record. Preserve any interrupted logs
before rerunning. The following command rehashes the full input, runs
verified con-ron and then Lean on it, and checks their terminal output.
The final receipt includes both wall times. Keep the proof stream
and evidence together across restarts.

```bash
python3 -B "$record/recheck_joined_export.py" \
  --stream "$scratch/consumers/remaining-consumers.ndjson" --bin "$lean_bin" \
  --evidence "$scratch/consumer-receipts" --pins "$record/frontier/input-pins.json"
```

The `evidence/interrupted-combined` directory records the first attempt.
Its last progress message has no standing as a terminal verdict.

For a machine with less available memory, `--workers 1` uses the pinned
con-ron's serial declaration loop. `--lean-first` reverses the two checker
invocations. Both options preserve the exact export bytes and verified
checker mode. The terminal receipts record the arguments actually used.

The Darwin release also records CPU time and memory from the running
checker processes. The optional observer reads the direct children of the
replay driver, selects the binaries by their complete paths, and polls
their kernel accounting counters every five seconds. It can attach after
a run has begun because these counters are cumulative. To repeat the
measurement, set `driver_pid` to the replay driver's process ID and
`usage_dir` to a scratch directory. Start the observer while the driver is
running. Its process exits when the driver does. Calculate the summary
after both checkers have finished.

```bash
resources="$record/evidence/consumers/resources"
cc -O2 -Wall -Wextra -Werror "$resources/darwin_checker_usage.c" -o "$usage_dir/observe"
"$usage_dir/observe" "$driver_pid" "$lean_bin" > "$usage_dir/usage.jsonl"
python3 -B "$resources/summarize_checker_usage.py" "$usage_dir" "$scratch/consumer-receipts"
```

Multiply the sum of user and system ticks by the recorded Mach timebase
to obtain nanoseconds. The summary rounds down to milliseconds. The last
pre-exit sample need not capture all final work. Report the accumulated
CPU time and lifetime peak footprint as observed lower bounds. Wall time
comes from the replay driver. The observer has no role in proof checking.

## Checking streams with the repository driver

The export catalogue records the file names produced by the generators.
For the five exports in this study, it also accepts the earlier catalogue
names when the generated name is absent. Both paths enforce the recorded
file size, SHA-256 and checker binary hash before starting a replay.

From the FM-06 track directory, the following command checks the 18 local
index-two control theorems using their generated stream. Set `control_dir`
to the directory containing `half-order.ndjson` and use a fresh receipt directory.

```sh
python3 reproduction/check_exports.py --exports "$control_dir" --bin "$lean_bin" \
  --out "$scratch/catalog-control" --target remaining-half-order
```

In the recorded catalogue test, both kernels accepted the generated name.
Lean also accepted the same bytes presented under the earlier name
`remaining-half-order.log`. The two tests have separate
[checker receipts](evidence/export-driver/). For the joined proof, select
`conditional-standard` and point `--exports` to the directory containing
`remaining-consumers.ndjson`. The catalogue driver uses one con-ron worker.
The measured joined replay used three, as recorded in the dedicated driver receipt.
