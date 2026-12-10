# Wave B: complete finite assembly accepted

## Result

At **05:08:47 Eastern on 10 December 2026** (10:08:47 UTC), the hosted Lean run accepted the concrete finite premise in the same environment as the global envelope. The earlier conditional adapter has now been supplied with the actual complete 100-batch aggregate.

The evidence comes from [run 48514539474](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48514539474), job `149041060718`, attempt 1, source commit `0fe9efe233b55ebd4b80b565fd34074abd56cda9`. The run's overall conclusion is **failure because of a later cleanup error**. Its scientific compilation and audit step, resource-recording step, and artifact upload all succeeded. These outcomes are preserved separately.

The accepted chain is:

1. `FM06.OddScale.B10000000Y167.completeOdd`: the complete aggregate for conductor bound 10,000,000, fixed budget 10,000,000, and cutoff 167.
2. `FM06.WaveB.oddPremise : OddPremise`: adapts the aggregate's nonzero typeclass and argument order without changing its domain.
3. `FM06.WaveB.finitePremise : FinitePremise`: supplies the exact finite proposition consumed by the global envelope.
4. `FM06.WaveB.globalSharpFromFinite`: derives the global conclusion conditional on the three remaining analytic premises.

`FinitePremise` asserts `SharpWitness n` for every natural modulus with `3 ≤ n ≤ 10,000,000`. The witness gives an integer generation cutoff at most `sharpBound n`, with strict inequality when `n > 3`. The aggregate and all five finite/interface roots report only `propext`, `Classical.choice`, and `Quot.sound`.

The remaining arguments of the conditional global theorem are **`MiddlePremises`, `LLSOutside`, and `TailArithmetic`**. This execution does not discharge those analytic obligations.

## Competing outcomes from the existing protocol

| Protocol alternative | Observation | Conclusion for this execution |
| --- | --- | --- |
| H1: all original modules import, the aggregate compiles, and the finite adapter passes the named-declaration audit | Both import and aggregate audits report 100 batches. The concrete finite adapter audit reports `PASS` in `full` mode. | Supported: the intended finite premise is discharged. |
| H2: recovery succeeds but import or elaboration exhausts memory, swap, disk, or the time allowance | All nine measured processes exited with code 0. The import, aggregate, and finite composition completed within their configured allowances. | Not observed. The measured resource result is specific to this environment. |
| H3: import identity, declaration types, argument order, or domain constraints fail | The accepted source/output identities agree, and the original finite proposition compiles. | Not observed. |

These alternatives are diagnostic. No prior or posterior probability of theorem truth is assigned. `PROTOCOL-SNAPSHOT.md` preserves the inspected protocol from research commit `b915a5bdef1d00e1379867323b5aa511c550226c`.

## Measured resources

| Process | Wall time | Peak resident memory (KiB) | Exit |
| --- | ---: | ---: | ---: |
| Recover 100 batches | 14:12.10 | 83,676 | 0 |
| Import-only probe | 9:11.92 | 11,862,600 | 0 |
| Complete aggregate | 7:28.77 | 11,991,888 | 0 |
| Finite interface adapter | 0:06.18 | 6,745,920 | 0 |
| Concrete finite composition | 7:35.07 | 11,840,184 | 0 |

The maximum measured process peak was **11.44 GiB**, in the aggregate compilation. The import and aggregate each had a 1,800-second process allowance; each finite module had a 3,600-second allowance; the job had a 180-minute allowance. The recorded physical memory was 16,760,320,000 bytes. The workflow provisioned 24 GiB additional swap and used byte-preserving Btrfs compression. Post-compilation `free` records about 1.24 GiB of system swap in use; this is a point-in-time system observation, not a process peak. No cgroup-limit file was included in this artifact.

Recovery records **89,461,723,864 logical import bytes** (83.32 GiB), **2,100 modules**, and **315,107 group-plus-batch roots**. The final sparse backing image occupied 20,413,595,648 allocated bytes (19.01 GiB). These inventory counts describe the recovered dependency set; they are not a count of independent replications. The selected result ZIP is only 744,955 bytes and does not contain that entire import set.

## Integrity readback

The preserved artifact is `fm06-wave-b-full100-48514539474-1.zip`, GitHub artifact `16392478080`, with SHA-256:

```text
4f41f9d9f578a0ac9b637038d94e5e6365d89c13bad27ae3a06c0893cb7bf9ad
```

The local readback verified **all 70 entries** in the artifact's original `SHA256SUMS`; all **71 ZIP file members**, including the manifest, match the extracted bytes and pass ZIP CRC checks. The uncompressed file inventory is 2,507,449 bytes. There were no missing, mismatched, or duplicate manifest paths.

The readback also checked batch IDs 0 through 99, unique batch roots, adjacent intervals from 3 through 10,000,000, agreement among recovery/plan/import/aggregate records, all six finite-source digests, compiled-output digests, resource digests, exact root sets, and standard axiom sets. The hosted assembly-control log records 16 passing controls. This local readback did not rerun Lean.

`CHECKSUM-READBACK.json` records the full original manifest inventory. The original `SHA256SUMS` remains inside the unchanged ZIP. Selected copies in `receipts/` and `sources/` are for convenient inspection; they do not constitute a replacement full extraction. `BUNDLE-SHA256SUMS` covers this selected evidence bundle and must not be confused with the original artifact manifest.

## Kernel acceptance and independent replay

This result establishes the protocol's **aggregate K** and **finite K** gates: successful stock-Lean compilation using the preserved, previously accepted producer modules. It does **not** establish the independent **R** gate for the accepted ten-million-domain aggregate or its finite composition. Export and independent checking of their actual dependency cones remain separate work.

The older [million-domain replay, run 48485977874](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48485977874), is a different endpoint. It exported the actual `B1000000Y167.completeOdd` proof but was cancelled while stock `leanchecker` was running. Its script had not reached a successful stock verdict or the subsequent `con-ron` verdict. It cannot supply this study's independent replay acceptance.

## Retained implementation failure

After the accepted finite audit, unmounting the temporary compressed import filesystem failed with `target is busy`, exit code 32. The exact holder was not logged. Artifact upload subsequently succeeded. `cleanup-excerpt.log` is a bounded excerpt of the retrieved job log, separate from the original artifact's contents.

The historical workflow retains its failed terminal state. The failed cleanup does not erase the recorded scientific success, and the scientific success does not convert the failed cleanup into a successful operation. A cleanup repair should preserve diagnostics, avoid removing a still-mounted backing image, and avoid automatically rerunning the completed proof campaign merely to change the status badge.

## Evidence map

- `FULL100-ACCEPTANCE.json`: compact scientific/operational status, source identity, roots, domain, resources, and open obligations.
- `CHECKSUM-READBACK.json`: original artifact and member-integrity checks.
- `receipts/`: original verdicts, recovery records, compiler logs, and resource observations copied without edits.
- `sources/`: original accepted aggregate and finite-interface source files copied without edits.
- The unchanged ZIP: complete original result artifact, including compiled outputs and original manifest.

No new theorem execution, independent replay, repository mutation, or public release was performed while preparing this local evidence bundle.
