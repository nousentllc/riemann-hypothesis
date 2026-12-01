# Chunk 0 reproduction

The upstream state is LLS `649ccd812871bba1c41e7a9783ac267d4bdce574`,
Lean 4.36.0 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, and the
[recorded dependency pins](../baseline/evidence/dependency-license-manifest.json).
Use a built LLS checkout with the pinned packages, Lean command-line tools,
`leanexport`, `leanchecker` and verified `con-ron`. Python 3.11 or later
provides the hashing helper used by the replay scripts.

Run from this record directory with an absolute directory for the existing
Lean binaries (`lean_bin`) and an absolute path to the built pinned LLS
checkout (`lls_checkout`). The scratch directory holds the exports, which
are roughly 270 MB each.

```bash
record="$(pwd)"
records="$(cd .. && pwd)"
scratch="$(mktemp -d)"

python3 -B "$record/generate_chunk0.py" "$records" "$scratch/segment" \
  > "$scratch/generation.json"

python3 "$record/replay_stretch.py" "$scratch/low" "$scratch" \
  "$scratch/low-receipts" --bin "$lean_bin" --lls "$lls_checkout" \
  --prefix-source "$record/claude/Chunk0" --records "$records"

python3 "$record/replay_segment.py" "$scratch" "$scratch/low" "$scratch/segment" \
  "$scratch/segment-receipts" --bin "$lean_bin" --lls "$lls_checkout" \
  --prepare-support "$records"

python3 "$record/replay_segment.py" "$scratch" "$scratch/low" "$scratch/segment" \
  "$scratch/compose-receipts" --bin "$lean_bin" --lls "$lls_checkout" \
  --composition-only

python3 "$record/audit_stream.py" "$scratch/low/chunk0_low_replay.ndjson" \
  "$scratch/low-receipts/export_low.json"
python3 "$record/audit_stream.py" "$scratch/segment/chunk0_segment.ndjson" \
  "$scratch/segment-receipts/export_segment.json"
```

The segment and low replay use separate module directories. To repeat the
standalone frontier investigation, regenerate with
`--lo 32771 --hi 32803 --mask-only`
into another empty directory, run the segment replay with that directory
as its build argument, and keep its own receipts.

The development receipts record the initial all-mask export for
`[1024,2048)`. Regenerate that candidate with `--mask-only` and the
default interval to reproduce the independent checker's reduction limit.

Recompute the numerical schedule and prime-power profile for the remaining
tail with the following command.

```bash
python3 -B "$record/generate_chunk0.py" "$records" "$scratch/survey" \
  --lo 2048 --hi 131072 --survey-only --baseline-csv-dir "$record/claude/survey"
```

The proof manifests preserve the actual exported root names, tool versions,
command times, exit codes and stream hashes. The whole-chunk checker
continues to use the original `[3,2^17)` range and relative widths.
