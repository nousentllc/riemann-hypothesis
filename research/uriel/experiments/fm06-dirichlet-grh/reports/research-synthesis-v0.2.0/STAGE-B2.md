# W14D.3 Stage B2 — receipt reconciliation

Historical protocol: three predetermined 512-row slices per cutoff, [0,512), [20480,20992), [40499,41011), three paired trials per slice. Original run [48389863727](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48389863727), [cutoff 13](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48389863727/job/148610382830), [cutoff 139](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48389863727/job/148610382525).

The detailed logs supersede the earlier "running" status, not the original Stage B failure. **Overall INCOMPLETE**: all six data compiles passed; all 18 optimized proof trials passed; 10/18 reference trials passed and eight timed out. The CI step label groups multiple operations and is not the failure diagnosis.

| Cutoff | Slice | Reference accepted | Optimized accepted | Reference median CPU s | Optimized median CPU s |
| ---: | --- | ---: | ---: | ---: | ---: |
| 13 | Initial | 3/3 | 3/3 | 11.18 | 7.83 |
| 13 | Middle | 1/3 | 3/3 | censored | 12.03 |
| 13 | Final | 0/3 | 3/3 | censored | 11.27 |
| 139 | Initial | 3/3 | 3/3 | 10.00 | 6.99 |
| 139 | Middle | 3/3 | 3/3 | 146.11 | 10.25 |
| 139 | Final | 0/3 | 3/3 | censored | 12.55 |

The cutoff-139 middle slice measured a 14.25x median total-CPU ratio on the completed matched trials. Censored groups are not assigned ordinary reference medians. The original 20,000-modulus Stage B run timed out compiling monolithic input before checker trials. This shard pilot is not complete-domain certification or extrapolated 100B feasibility. No new Lean proof replay is claimed.
