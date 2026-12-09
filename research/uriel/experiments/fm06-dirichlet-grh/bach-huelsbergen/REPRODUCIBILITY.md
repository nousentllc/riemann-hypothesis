# Verification and reproduction

Run the following from this campaign directory. Python 3.10 or newer is required for the archive verifier. Scientific replay additionally requires SymPy, NumPy where used by the parent sweep, a C++17 compiler, and zlib for the parent sweep. The original shell runners target GNU/Linux (`sha256sum`, GNU `/usr/bin/time -f`); macOS requires corresponding tool adaptations. No paid API or cloud run is needed for archive verification.

## Verify and materialize

```sh
python3 verify.py
python3 verify.py --materialize w04-w06 --output /tmp/fm06-w04-w06-replay
cd /tmp/fm06-w04-w06-replay
sha256sum -c SHA256SUMS
python3 code/validate_extension.py
```

Choose a new output directory if the example already exists. Materialization dereferences deduplicated files, making the original copy-based scripts self-contained. The version manifests describe the sanitized selection, not the original ZIPs. Original source archive hashes and checks are in `provenance/input-manifest-verification.json`.

`validate_extension.py` reconciles **recorded** receipts. It does not execute the large scans or establish mathematical soundness by checking hashes. `python3 code/validate_extension.py --require-full` must exit **3** on the packaged receipts because the all-order target remains open.

## Fresh computation

On GNU/Linux, from the materialized W04/W06 directory:

```sh
bash reproduce.sh
```

The default repeats the quadratic search, local endpoint checks, factorization controls, cutoff-7 positive control and two 20-million candidate pilots. `bash reproduce.sh recorded-extension` also repeats the larger recorded extension. These commands are reproducibility instructions, not a claim that the full scans were rerun during packaging. Resource measurements in the original receipts describe their original host, not guaranteed future performance.

For W03–W05, materialize `w03-w05` into another new directory. `bash reproduce.sh full` reproduces its ten-billion extension. The original generation routines may overwrite derived summaries in that disposable copy. The v6 baseline sweep is retained under `versions/parent-v6/subgroup-record-sweep`; materialize `parent-v6` before following its README. The specialist Paper I point-check script takes the materialized parent root and a fresh output filename.

Paper I's PDF-source audit requires legally obtained source PDFs and the exact Reviewer 2 `uniform_hnf_sample.py` and `exact_cutoff.py`. Both dependencies are now recovered at `../handoff/reviewer2-recovery/code/` and verified against the original archive. Pass that recovery directory as `--revision-dir` to the unchanged audit script, with the materialized parent sweep and prior point audit described in `versions/paper-i-r3/README.md`. The original PDFs are not redistributed. The audit was not rerun during this documentation refresh. See the [recovery index](../handoff/reviewer2-recovery/INDEX.md).

## Exact remaining shard plan

The 88 inclusive intervals in `versions/w04-w06/shard-plan.csv` partition 12,200,000,001–99,980,000,000 without gaps or overlaps: 87,780,000,000 minimal-cost candidates. After materialization, on GNU/Linux:

```sh
bash run_shard.sh missing-001 /path/to/new-shard-output 4
```

Repeat for the other shard identifiers listed in the CSV, subject to available resources and execution authorization. No shard was launched by this packaging operation. Each runner records source, executable and output digests and refuses to overwrite its principal receipts. Collect completed outputs and run:

```sh
python3 code/validate_extension.py --extra-dir /path/to/new-shard-output --require-full
```

Investigate any obstruction or failed run. Only complete, reconciled odd-order coverage plus the quadratic evidence could support the proposed global envelope; disjoint high-end minimal-cost checks do not establish a global prefix.

## Lean candidates

From the materialized W04/W06 directory, `bash lean/check.sh` specifies the pinned build and axiom-readback steps. It may download Lean/Mathlib dependencies and is not run automatically. The archived attempt stopped before elaboration with exit 127; packaging did not attempt a fresh build. There is no checked axiom inventory. Conductor-shape formalization, the computation-to-record-envelope bridge, and endpoint certificates remain additional obligations even after the two candidate modules compile.

## Checks repeated during packaging

- All 541 original manifest entries checked, including overlapping v6 nested manifests; four requested archives plus the v6 parent were available.
- W03–W05 and W04/W06 coverage receipts reconciled; shard boundaries independently summed; the global completion gate rejected the current gap.
- C++ factorization/positive-control sources compiled locally; 6,492 SymPy comparisons matched and all 619 parent positive-control hits were reproduced.
- All 11 candidate thresholds were recomputed through HNF and primary-rank methods.
- Archive file hashes, selected PDF identities, deduplication links, source lineage and changed Git paths checked.

These are bounded validation checks, not a fresh billion-scale replication, external specialist review, or Lean proof.
