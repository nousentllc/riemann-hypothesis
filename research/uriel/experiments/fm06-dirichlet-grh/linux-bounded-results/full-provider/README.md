# Full Dirichlet nonvanishing provider on standard Linux

The workflow targeted `LFunction_ne_zero_of_half_lt_re` from `Main` at provider revision `507a75d91d131d627b380df4e32f6e9fb21dd067`. The job conclusion was **failure**. The joint selected-declaration checks remain in their prior receipt. Discharged Bach and Miller were outside this run's roots. [Terminal GitHub job](https://github.com/nousentllc/riemann-hypothesis/actions/runs/47054779269/job/144075309321)

Actual full import and readback

```lean
LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf
'LFunction_ne_zero_of_half_lt_re' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The exporter stopped at 2,421,956,608 stream bytes, with exit status 1. Stock Lean reported **No terminal verdict**. Verified con-ron reported **No terminal verdict**.

The first run restored all 149,395 provider modules and stopped during Lean import. The object file named in its error was recovered from the same archive at the expected hash. The default mapping ceiling was 262,144; the ceiling used for the final attempt was 1,048,576. The largest observed mapping count across those import attempts was 804,299. Readback mapping counts were sampled about once per second. The default-limit import failed and the higher-limit import completed on the same restored objects. [Original run](https://github.com/nousentllc/riemann-hypothesis/actions/runs/47049492151/job/144057508790) · [Upstream map-count diagnosis](https://github.com/leanprover-community/riemann-hypothesis/issues/29)

## Resource measurements

| Measurement | Joint 25 | Full provider |
|---|---:|---:|
| Full driver (wall seconds) | 2165.051 | 3562.702 |
| Highest measured timed process RSS (GiB) | 10.30 | 9.37 |
| Peak sampled increase in occupied disk (GiB) | 14.78 | 87.91 |
| Highest sampled process descriptor count | 12 | 12 |
| Soft / hard descriptor limits | 65,536 / 65,536 | 65,536 / 65,536 |

| Stage | Joint wall s | Full wall s | Joint peak GiB | Full peak GiB | Joint sampled FDs | Full sampled FDs | Full exit |
|---|---:|---:|---:|---:|---:|---:|---:|
| Default-limit readback | 3.754 | 36.353 | 8.38 | 6.45 | 12 | 12 | 1 |
| Retest readback | — | 1191.455 | — | 9.37 | — | 12 | 0 |
| Export | 143.123 | 1765.856 | 10.30 | 9.31 | 12 | 12 | 1 |
| Stock Lean | 1203.315 | — | 3.53 | — | 12 | — | — |
| Verified con-ron | 502.445 | — | 5.54 | — | 4 | — | — |

Terminal count of verified module restorations was **149,395 of 149,395**. The restored Lean objects occupied 74.82 GiB by allocated-block count (73.14 GiB logical). This count omits dependencies outside the provider overlay, directory metadata and temporary state. The last recorded free space during restoration was 2.25 GiB. The minimum sampled host `MemAvailable` was 8.88 GiB. Observed limits or dispositions were **filesystem-out-of-space**. Cgroup memory event deltas were low +0, high +0, max +0, oom +0, oom_kill +0, oom_group_kill +0, sock_throttled +17. A missing stage measurement is shown as a dash.

The provider archive manifest was pinned by hash and small transfer batches were verified before extraction. The full job measured disk at half-second intervals and timed child process file descriptors at quarter-second intervals. RSS is per timed child. Whole-host `MemAvailable` is a pressure indicator. If the runner ends without a final sample, the progress records remain lower bounds on completed work.

## Report and reproduction

Sections 49–52 of [From Finite Certification to the Dirichlet Provider](paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.pdf) give the statement, matched import control, measured stages and implication for the provider replay. [Editable TeX](paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.tex) · [Comparison JSON](comparison.json) · [Reproducibility ZIP](FM06-Full-Provider-Linux-Replay.zip)

Re-run the workflow at `ac232cc789cc6be3335b59cca6eff81bf759da0a` for the pinned procedure. The archive includes both run logs and drivers, the input hashes, and the offline analyzer. To verify the archive after extraction, run:

```sh
python3 analyze.py --output reproduced.json
cmp comparison.json reproduced.json
shasum -a 256 -c SHA256SUMS
```

See the [pinned upstream verification notes](https://github.com/leanprover-community/riemann-hypothesis/blob/507a75d91d131d627b380df4e32f6e9fb21dd067/verification/NOTES.md) for the earlier, broader export and different checker setup. Its reported values are historical comparisons. The measurements in this report come from the single-root workflow.
