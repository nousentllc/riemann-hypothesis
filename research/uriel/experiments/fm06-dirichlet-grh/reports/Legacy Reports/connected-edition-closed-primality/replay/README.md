# Replaying the terminating Miller theorem

The source entry point is `ClosedPrimality.lean`. The theorem quantifies over every natural number. The executable reference is `FM06.LogGap.unlimitedMiller`. Its formal specification uses `Nat.Prime`.

## Rebuild using the genuine provider

Use Lean 4.36.0 (611c117) and the dependencies in the preceding FM-06 edition. Build the provider's genuine `DischargedApplications` module with the completed FM-06 finite certificates and the reference module `UnlimitedCutoff`. Put those compiled modules and their pinned imports on `LEAN_PATH`. Run the following from the directory containing the theorem source.

```sh
lean -j1 -o ClosedPrimality.olean ClosedPrimality.lean
leanexport ClosedPrimality -- FM06.Primality.decidesPrime > primality.ndjson
shasum -a 256 primality.ndjson
MIMALLOC_GENERIC_COLLECT=1000000 leanchecker --from-export primality.ndjson
con-ron --verified --jobs=1 primality.ndjson
```

Use con-ron revision `3f22699b8fd370f97fa9a784f7df7c5decf8e100` with the default allocator and `cargo build --locked --release -p con-ron --bin con-ron`. A fresh single-root traversal can assign different identifiers and omit declarations retained by the archived two-root prefix. Record its own size, digest and checker receipts.

## Reconstruct the byte-identified linked export

Three inputs are required in addition to the scripts in this directory. `BASE` is the private recovery directory for the earlier two-root Bach and Miller proof. It holds the mixed reference archive named `provider.ndjson.zst`, the ordered delta `three-axiom.delta.zst`, its plan `three-axiom.plan`, and a native `proof_delta` built from the preceding edition's C++ source. `ARITH` is the earlier dual-accepted `UnlimitedCutoff.ndjson` stream. `HERE` is this directory. The recovery scripts consume those existing bytes. The public Git package contains the recipe, sources, checksums and receipts. An operator rebuilding from the pinned source can use the preceding section without the private archives.

```sh
mkdir -p work
c++ -std=c++20 -O2 base_index.cc -o work/base_index
: > work/empty.ndjson
set -o pipefail
python3 -B recover_and_link.py --index --archive "$BASE" --recovery "$HERE" \
  --work work/indexing --suffix work/empty.ndjson --receipt work/base-only.json \
  | work/base_index 2>work/counts.json | zstd -1 -o work/base-index.ndjson.zst
python3 -B application_control.py --reference "$ARITH" \
  --receipt receipts/reference-stream.json --output work/bound-control.ndjson \
  --independent-template work/application-template.ndjson
python3 -B link_export.py --template work/application-template.ndjson \
  --counts work/counts.json --index work/base-index.ndjson.zst \
  --output work/suffix.ndjson --audit work/links.json
python3 -B recover_and_link.py --emit --archive "$BASE" --recovery "$HERE" \
  --work work/output --suffix work/suffix.ndjson --receipt work/identity.json > primality.ndjson
shasum -a 256 primality.ndjson
```

Verify the complete SHA-256 against `receipts/closed-stream.json` before running the two full-file checker commands. For the fresh application elaboration against the exact Ankeny interface use `emit_template.py`. Its explicitly named fixture introduces a fourth axiom. The fixture stream is an intermediate artifact. The archive reconstruction resolves the same name to the earlier proof-bearing theorem and refuses to add an axiom to the extension.

## Local controls

`link_controls.py` generates separate small modules for a genuine proof, its interface, and its consumer. Both kernels should accept the linked theorem and return a positive error status for its ill-typed mutation. `check_stream.py` replays either the universally quantified bound-control stream or a regular full proof file. It identifies each checker binary and saves both output channels. The full-file local attempts use `local_reader.c` and `local_replay.py` on macOS. The producer streams the private reference and the checker opens a regular file. The adapter retains a buffer ahead of the read position and releases consumed disk extents. Its guard records an explicit disposition if the machine reaches a memory or disk limit. A terminal acceptance requires a complete input digest, the checker’s success marker and exit zero. The maximum observed read position measures file access, not proof-checking progress.

## Linux page-size experiment on Apple Silicon

See `host-memory/README.md` for the guest inputs, order, process counters and four checker verdicts. The matched proof has SHA-256 `4683e113851e1c800dc7b0d563e7a3eff3acba7dc58e2c5d951cc35048c79260`.

The final-byte readback in `receipts/final-root-readback.json` independently resolves the type and proof from the emitted suffix. Reproduce it with `read_linked_root.py --suffix work/suffix.ndjson --identity receipts/closed-stream.json --index work/base-index.ndjson.zst --comparison receipts/root-comparison.json --output work/final-root.json`.

## Independent audit of reused declarations

Build overlap.cc with C++20 and simdjson 3.10.1. Give the program the original arithmetic export as its first argument and stream the exact recovered two-root prefix on standard input. For example, replace work/base_index in the reconstruction pipeline with work/overlap "$ARITH" and save the JSON output. The matching dictionary distinguishes structural records by full key equality. The sparse index uses a presence bit per candidate base expression and a rank table to recover matched reference IDs. This allows a complete scan of the billion-expression prefix. The output counts individually named declarations, including constructors and recursors inside inductive groups. The control stream and its ill-typed mutation test detection of one changed body.

The exact comparison retains printed binder names. `trace_shared.py` decodes the recursor records for `LT` and `LE` directly from the first 166,680 bytes of the archived stream and the first 16,668 bytes of the arithmetic stream. The path-level diagnostic is in `receipts/overlap/order-structures.json`.

For the second full comparison, append `--erase-binder-names` to the overlap executable's arguments. This omits only the local name field of `lam`, `forallE` and `letE`. Bound-variable indices, global names, universe parameters, binder information and declaration metadata remain in the keys. Use `describe_overlap.py --mode 'ignore local binder names'` to label its receipt. The `--headers-only` mode consumes the decompressed base index and compares declaration metadata after erasing expression references. Each comparison has a separate receipt.

The secondary controls distinguish representational choices from a changed proof. Run `binder_controls.py --controls work/controls --output work/binder-controls --binary work/overlap --stock "$STOCK_BIN_DIR" --conron "$CONRON_BIN_DIR"` after generating the small controls. Use `audit_suffix.py` to check every added declaration.

```sh
python3 -B audit_suffix.py --reference work/application-template.ndjson \
  --binary work/overlap --index work/base-index.ndjson.zst --counts work/counts.json \
  --identity receipts/closed-stream.json --suffix work/suffix.ndjson --output work/extension-equality.json
```

The direct-reference inventory in `receipts/direct-boundary.json` lists the earlier constant and projection names that actually occur in the added expressions. To reproduce it, call `boundary_names.py` with the binder-insensitive comparison summary, the extension-equality receipt, the suffix and the frozen base index. This inventory excludes implicit unfolding during type conversion. The path-by-path expansion for the sole directly referenced residual theorem is in `receipts/boundary-theorem.json`. Run `trace_boundary_theorem.py` against the frozen reference and the same archive inputs to reproduce it.

## Full-host measurement protocol

On an existing Linux host, run linux_full_replay.py with --proof, --identity, --conron, --stock and a fresh --output directory. The program verifies the complete proof before and after each checker and records the kernel version, VM-wide and per-size THP policy, checker-specific anonymous huge pages, RSS, swap, cgroup limits and pressure, free disk, file limits, major and minor faults, and terminal outcomes. It starts con-ron and stock Lean sequentially and preserves the configured host page policy.

Published logs abbreviate the local workspace path as `<workspace>`. The package manifest identifies each published copy by SHA-256. Where a log includes a local path, the original checker receipt preserves the digest taken before that substitution.
