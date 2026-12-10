# Measured independent-replay continuation

## Recorded evidence and present limit

The one-million-domain replay [run 48485977874](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48485977874) used source `42d0131c68cae1c06878340caf1fd48a2dc91d84`. Lean accepted `FM06.OddScale.B1000000Y167.completeOdd`, then the exporter completed a **1,332,467,933-byte** stream of **24,619,215 records** at 06:44:11 UTC. Its SHA-256 is `8cee3b90768ba2d3e32904e2b2177c442416e427620f8fd68d265a8d6b791f1d`. The job was cancelled around its configured 180-minute limit; the log does not explicitly identify the cancellation trigger. At cleanup, the running checker process was `leanchecker`. There is no stock replay acceptance line and no independent con-ron acceptance. The bottleneck stage is therefore identified; its CPU/memory cause is not established by the available terminal log.

Artifact `16390965062`, `fm06-w14h-replay-1m-assembly-48485977874-1`, is **225,715,427 bytes**, archive SHA-256 `cf0c8f003f209e6def6802b6e09f58f27621c39dd915894638c8f46c4dfabdf3`. It has not been downloaded by this agent. The upload includes the output directory; the pinned script compresses/removes `proof.ndjson` only after both checker acceptances. Thus the retained artifact is a candidate source of the already-exported proof bytes. Its contents and resource files must be inspected and hashed before this inference becomes an assertion about reusable bytes.

The complete ten-million result has **kernel acceptance**, including the exact `FinitePremise` adapter. That result does not inherit independent replay acceptance from smaller domains or from the small interface gate below.

## Checker provenance correction

Existing W07, W14, 20K, and 1M replay workflows use **the con-ron binary bundled with Lean 4.35.0**. The examined replay script copies it from `$(lean --print-prefix)/bin/con-ron`; it does not build con-ron from source. A source-built checker is a new, separately recorded gate.

Official sources inspected on December 10:

- [Lean 4.35 release documentation](https://lean-lang.org/doc/reference/latest/releases/v4.35.0/) describes the bundled export and replay checkers.
- [con-ron source commit 27711c4d1d27fbde2db91f499705f6bb8f504dde](https://github.com/leanprover/con-ron/tree/27711c4d1d27fbde2db91f499705f6bb8f504dde), dated December 8, supplies the source-built candidate.
- Its [Cargo.lock](https://github.com/leanprover/con-ron/blob/27711c4d1d27fbde2db91f499705f6bb8f504dde/Cargo.lock) has Git blob `e64f98d8f6a9e09f9e7d7949241783b7b81090af`.
- Its [workspace manifest](https://github.com/leanprover/con-ron/blob/27711c4d1d27fbde2db91f499705f6bb8f504dde/Cargo.toml) enables release overflow checks. The [binary manifest](https://github.com/leanprover/con-ron/blob/27711c4d1d27fbde2db91f499705f6bb8f504dde/crates/con-ron/Cargo.toml) uses Rust edition 2021 and the default mimalloc feature. No upstream Rust toolchain file was found at this pin.

`build_con_ron.sh` validates the commit and lockfile, records the actual Rust/Cargo versions, builds with locked dependencies, keeps overflow checks on, and hashes the binary. Its 900-second build limit is a chosen operational budget, not a measured build-time prediction. This step builds the checker executable; it does not re-prove the upstream checker consistency development.

## Immediate bounded gate: tail arithmetic plus modulus-three obstruction

The newly prepared `W09SharpAssembly` imports `W09TailAdapter`, which imports only `W09GlobalEnvelope` and `W09UniformTail`. It retains `FinitePremise` as an argument in its conditional global statements. It does **not** import `OddScaleAll10M` or the actual finite aggregate. The supplied fixed two-root list is:

1. `FM06.W09.TailAdapter.tailArithmetic`
2. `FM06.W09.SharpAssembly.noStrictAtThree`

This tests actual proof bytes for the arithmetic tail connection and the unconditional lower obstruction at three. It does not discharge the finite independent replay, `MiddlePremises`, or `LLSOutside`; nor does this two-root replay claim to cover the other conditional equality/strictness declarations.

After the pinned Lean project compiles these modules, the commands are:

```bash
# con-ron-source is a separate checkout of the full commit above.
bash build_con_ron.sh "$GITHUB_WORKSPACE/con-ron-source" "$RUNNER_TEMP/checker-build"

# Execute from the already-built Lean project directory.
bash /absolute/path/replay_small_cone.sh \
  "$RUNNER_TEMP/tail-small-replay" \
  "$RUNNER_TEMP/checker-build/bin/con-ron-source-built" \
  /absolute/path/inspect_export.py
```

Pinned proof environment:

| Input | Pin |
|---|---|
| Lean | 4.35.0; compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Materialized W04–W06 checkpoint | `107a1194d4f48458a66340935fb889d03b13ab09` |
| Elan | 4.2.2; tarball SHA-256 `40ec208731c4696ac80982ca29e7ad4c2c7c4fe410964d0131c581dd3240de79` |
| Inventory inspector | Existing W14H script, Git blob `659429a0509ed240bec427e4578f935d6c3d866d` |
| Tail/assembly source | Exact new continuation commit; the driver records source and binary SHA-256 |

The driver caps export at 600 seconds and records its GNU time receipt. It checks complete named theorem records and restricts declared axioms to `propext`, `Classical.choice`, and `Quot.sound`. An export over **512 MiB** is retained with `DEFERRED` and is not fed blindly into this small-cone gate. This threshold is an explicit resource policy; the export size has not yet been measured. Each checker then receives the **same SHA-256-checked bytes**, with a separate **900-second** cap and 15-second termination grace. A stock timeout does not skip con-ron. Every command exit and both terminal acceptance messages are required for `PASS`. Preserve the raw stream and all receipts with artifact upload under `if: always()`.

Measured nearby compilation evidence supports attempting a small-interface gate, but not a replay-time forecast: in full100 the global-envelope compilation was 7.19 seconds at 6,700,072 KiB max RSS, while the actual 100-batch import was 9:11.92 at 11,862,600 KiB. Compilation time/RSS does not establish export or replay time/RSS. No probability or export-size estimate is assigned.

## Minimal next action for the older million-domain stream

First recover artifact 16390965062 once, validate its archive SHA-256, inspect its original manifest and export/resource receipts, and locate the exact stream. Verify the SHA-256 and inventory above. If these bytes are present, reuse them; do not rebuild the finite proof just to reproduce the export.

Before another long stock replay, run one **bounded 300-second diagnostic** against the retained stream, with `/usr/bin/time -v`, explicit timeout, process RSS/CPU samples every five seconds, free memory/swap, and cgroup memory events captured. The purpose is to distinguish sustained checking from memory pressure or a stalled process. Preserve an `INCOMPLETE` verdict on timeout. This short probe cannot establish acceptance or extrapolate runtime reliably from a single sample. Its result, together with the archived `stock.time` if available, determines whether a larger host or a separately allocated longer gate is justified. Run the independently built con-ron as its own bounded checker gate so a stock timeout cannot block all independent evidence. Do not report replay acceptance unless the relevant checker terminates successfully on the unchanged complete stream.
