# Recovered one-million-domain proof export

**The exact completed export is present, verified, and reusable without rebuilding the finite proof. Independent replay acceptance remains unestablished.** The recovery pass executed no Lean compiler, proof checker, workflow, or remote mutation. A subsequent, separately authorized 300-second source-built con-ron probe is recorded under `replay-probe/`; it ended with timeout exit 124 and an incomplete verdict.

## Provenance and integrity

- Repository: `nousentllc/riemann-hypothesis`.
- Run: [48485977874](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48485977874); job `148944825389`, attempt 1.
- Workflow source: `42d0131c68cae1c06878340caf1fd48a2dc91d84`.
- Artifact: [16390965062](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48485977874/artifacts/16390965062), `fm06-w14h-replay-1m-assembly-48485977874-1.zip`.
- Archive: **225,715,427 bytes**, SHA-256 `cf0c8f003f209e6def6802b6e09f58f27621c39dd915894638c8f46c4dfabdf3`.

All **360 archive members** passed CRC checks. All **61 manifest references** passed SHA-256 verification: 43 entries in the original root manifest, 13 source references, four checker-binary references, and one proof-stream reference. Those references cover 48 unique members. A newly computed digest inventory records every archive member separately.

The original root `SHA256SUMS` was written before replay and **does not cover the replay directory**. The replay binary and export manifests were checked independently with paths resolved relative to their own directories. The selected local receipts are a subset of the full archive; use `SELECTED-RECEIPTS-SHA256SUMS` to verify that subset. The original manifests retained under `receipts/` describe archive entries, not a fully extracted directory.

## Actual exported proof

The stream was read and parsed directly from the ZIP, without extracting the 1.3 GB file. Every NDJSON record was parsed. Recomputed hash, length, record count, root record, and axiom inventory exactly match the archived export inventory:

| Field | Verified result |
|---|---|
| Archive member | `replay/proof.ndjson` |
| Bytes | **1,332,467,933** |
| Records | **24,619,215** |
| SHA-256 | `8cee3b90768ba2d3e32904e2b2177c442416e427620f8fd68d265a8d6b791f1d` |
| Root | `FM06.OddScale.B1000000Y167.completeOdd` |
| Root kind | `thm`, with actual proof value |
| Type / proof value IDs | `23517811` / `23524050` |
| Declared axioms | `Classical.choice`, `Quot.sound`, `propext` |
| Export format / exporter | `3.1.0` / `lean4export 3.1.0` |
| Lean | `4.35.0`, compiler `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |

This is an integrity and inventory finding, not a newly completed kernel replay. The existing assembly verdict is `PASS`; the cancelled stock replay supplies no terminal acceptance.

## Resource evidence and limits

| Completed stage | Wall time | User / system CPU | Maximum RSS | Exit |
|---|---:|---:|---:|---:|
| Aggregate assembly | 35.19 s | 6.99 / 5.25 s | 8,255,152 KiB | 0 |
| Export | 67.13 s | 62.13 / 4.67 s | 9,096,588 KiB | 0 |

The exporter used 99% CPU according to its completed GNU time receipt. That measurement applies to export, not subsequent stock checking.

Both `replay/stock.log` and `replay/stock.time` are **zero bytes**. There is no `con-ron.log`, `con-ron.time`, or terminal replay-verdict file. The archived file inventory contains no stock RSS samples, cgroup memory events, or OOM diagnostic. The runner log records cancellation and later termination of an orphan `leanchecker` process. Its timing is consistent with the configured three-hour job limit, but the cancellation trigger is not explicitly recorded.

Consequently, the evidence identifies stock checking as the unfinished stage. It does **not** establish whether CPU demand, memory pressure, or another factor caused the long runtime. Empty stock resource files cannot justify a CPU-bound or OOM diagnosis.

## Reuse boundary

An authorized continuation can extract the single verified stream and run the checkers against those unchanged bytes. Rebuilding the finite aggregate or re-exporting it is unnecessary for that purpose. The archive contains copies and hashes of the prior executables, but does not include a complete Lean runtime installation; supply the pinned Lean 4.35.0 toolchain for stock replay. Preserve the exact stream digest before and after every checker.

The separate two-root tail/interface replay has a different scope. Its result cannot supply independent acceptance for this million-domain stream or for the full ten-million aggregate.

## Local evidence

- `VERIFICATION.json`: archive/member checks, all manifest references, metadata, reconstructed proof inventory.
- `REPLAY-REUSABILITY.json`: compact scientific status and parsed resource receipts.
- `ZIP-INVENTORY.json` and `MEMBER-SHA256.json`: full member inventory and newly computed member digests.
- `receipts/`: exact selected original manifests, source/assembly receipts, inventory, and resource files, including the two empty stock files.
- `cancellation-excerpt.log`: decisive lines retained from the original hosted-job log.
- `verify_archive.py`: reproducible read-only verifier; it does not execute proof bytes or checker binaries.

## Durable exact archive

The complete original ZIP is now preserved in four checked parts under `../evidence/million-export/` at Git commit `a47c2c86844e18aff822145b16042bfa937a4721`. Use `../evidence/restore_archive.py` with its `ARCHIVE.json` to reconstruct the exact 225,715,427-byte archive. The present compact packet supplements that complete proof custody with the fresh bounded probe; it does not replace the original archive.
