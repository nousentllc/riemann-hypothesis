# Joint replay of the 25 selected provider declarations

Both checkers accepted the same 2,417,874,346-byte stream, SHA-256 `fb96e453ed25d320aed22a0fa9cc807bc05f50ec1b098f0fef54c2966b5b84b6`. Stock Lean reported acceptance and verified con-ron accepted 174,334 declarations. The independent stream audit found all 25 requested roots with their recorded type and value identifiers, comprising 23 theorem proofs and two proposition definitions. All named readbacks matched the frozen Mac readback. The stream contains exactly `propext`, `Classical.choice` and `Quot.sound` as axiom declarations. [Terminal GitHub job and log](https://github.com/nousentllc/riemann-hypothesis/actions/runs/47041936277/job/144032169083)

The run restores 2,795 distinct provider modules, rebuilds the 23 source files that own the selected declarations, and builds one Lean harness. The owner rebuild order respects the three transitive dependencies between selected source files. Their individual closures would sum to 5,785 modules if counted independently. Mathlib and the Lean runtime are pinned separately.

The earlier coverage used eleven streams totaling 9,003,860,222 bytes. The joint stream uses 73.1% fewer bytes than that sum. Earlier streams repeat declarations and serialization records, so summing them measures stored bytes for those runs. The comparison JSON lists each older stream and its receipt. The full Dirichlet nonvanishing theorem and its discharged Bach and Miller applications still require their own checker receipts.

## Measured comparison

| Stage | 09 wall s | Joint wall s | 09 peak GiB | Joint peak GiB | 09 sampled FDs | Joint sampled FDs |
|---|---:|---:|---:|---:|---:|---:|
| Readback | 2.252 | 3.754 | 7.11 | 8.38 | 12 | 12 |
| Export | 24.022 | 143.123 | 7.39 | 10.30 | 12 | 12 |
| Stock Lean | 100.090 | 1203.315 | 0.91 | 3.53 | 12 | 12 |
| Verified con-ron | 68.050 | 502.445 | 1.49 | 5.54 | 4 | 4 |

| Resource | bounded-09 | Joint 25 |
|---|---:|---:|
| Full driver, wall seconds | 276.250 | 2165.051 |
| Export and both checkers, wall seconds | 192.162 | 1848.883 |
| Highest measured process RSS, GiB | 7.39 | 10.30 |
| Peak increase in occupied disk, GiB | 11.44 | 14.78 |
| Highest sampled open-file count | 12 | 12 |
| Soft / hard descriptor limits | 65,536 / 65,536 | 65,536 / 65,536 |
| con-ron declarations | 65,336 | 174,334 |

Both jobs use identical Lean and checker binaries. Their Ubuntu image revisions were `20261129.29.1` and `20261122.23.1`. RSS is the peak for one timed process. Disk is the largest sampled increase on the working volume, observed every half second. Open-file counts are quarter-second observations of readable timed child processes and may miss brief peaks. Full-driver times include dependency restoration, source compilation, readback, the stream audit and both checkers. These measurements come from one run per workload.

The first joint attempt stopped before export after 1161.64 seconds. Public cache transfers encountered connection resets and timeouts. The retry bounded connection time and transfer stalls, and retried transient errors with the same URL and SHA-256 pins. The successful run's timings exclude the earlier attempt. [Initial attempt](https://github.com/nousentllc/riemann-hypothesis/actions/runs/47039380102/job/144023578913)

## Report and reproduction

Sections 46–48 of [From Finite Certification to the Dirichlet Provider](paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.pdf) describe the joint result. [Editable TeX](paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.tex) · [Comparison JSON](comparison.json) · [Reproducibility ZIP](FM06-Joint-25-Linux-Replay.zip)

The archive includes the baseline, first attempt and retry logs, both joint driver revisions and workflows, the 25-root manifest and owner ordering, the historical compact receipts, the comparison program and the report. To audit offline, extract the archive and run from its root.

```sh
python3 compare.py --output reproduced.json
cmp comparison.json reproduced.json
python3 audit_controls.py
shasum -a 256 -c SHA256SUMS
```

Run the pinned workflow at `4b6e20c7b8072ebfd51d20108674384fe600309b` to regenerate the large proof stream with the original Lean toolchain and both checker commands. The archive binds the expected stream bytes and SHA-256 but omits the stream itself. Rebuild the report with `python3 build_tex.py --verify-copy` from the paper directory with LuaLaTeX and the indicated packages.
