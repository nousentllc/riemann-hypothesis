# W14D.7 — High-conductor scaling at fixed local width

## Scope and rationale

B=1,000,000 (100 groups, k=0,49,99) and B=10,000,000 (1000 groups, k=0,499,999), y=167, local width 64. Keep the existing generator, checker, data decoder, audit, toolchain and source pins fixed. Pilot at the actual 10M budget in addition to 1M to detect growth in low-conductor repeated-basis work and high-conductor primality/modular work. Equal interval widths do not imply equal arithmetic workload. First/middle/last fixed before execution. No full-domain coverage or extrapolated acceptance.

## Executed independent numerical preflight (N)

[Exact code](independent-preflight.js) · [verdict](PILOT-PREFLIGHT.json), source commit 1b4488f5138fa38fab109ac5c347edced2f1740f. Separate exact integer sieve and direct rank recomputation; independent implementation of the same mathematical criterion, not proof-export replay or independent external replication. The 20k control reproduces all 5969 pairs, 6008 bases, 7290 labels and minimum 20207; leaf count differs because this control is one group, not eight. Six pilot intervals, no budget failures.

| B | k | lo–hi | pairs | bases | labels | min lower |
|---:|---:|---|---:|---:|---:|---:|
|1M|0|3–10001|3077|4972|5948|1001817|
|1M|49|490002–500001|2599|2599|3367|62408689|
|1M|99|990001–1000000|2494|2494|3257|135813717|
|10M|0|3–10001|3077|6280|7515|10153433|
|10M|499|4990002–5000001|2359|2359|3132|683748779|
|10M|999|9990001–10000000|2303|2303|3120|1029056623|

Low interval at identical f support grows from 4972 to 6280 basis blocks (26.31%) when budget increases 10x; high groups need only one block per admissible pair in these intervals. High magnitude primality cost may dominate despite fewer pairs. This is a prespecified structural contrast, not a timing result. The observed 1.755s preflight includes the sieve and all seven cases in the current execution environment; do not compare with CI Lean time.

## Formal gate (candidate)

Six independent local jobs, same 600s data / 900s proof timeouts as accepted 100k campaign. Exact expected independent arithmetic counts checked against producer plan before Lean compilation. Audit actual group theorem, source and olean hashes, axioms and controls. Collect user/system/wall and peak RSS separately. No aggregate is requested because the pilot deliberately omits intermediate groups. Treat all group receipts individually; only terminal PASS merits K at exact intervals. A production campaign must cover every conductor from 3 through B at the target budget and consume checked theorem modules. Consider 1M intermediate assembly to measure transitive import memory before 10M full production. Do not replace theorem inputs by status or checksums. No new R until verified serialized export replay.

## Complete one-million-conductor numerical preflight (N)

Complete 1M numerical preflight now executed over all 100 groups, with 999,998 contiguous slots, 259,798 admissible pairs, 138,354 distinct admissible conductors, 261,693 selected full-rank basis blocks, 336,453 selected labels, 15,700 leaves, minimum lower budget 1,001,817 and zero failures. The shape count and rank histogram reproduce the prior inventory exactly. 257,914 pairs require one basis, 1,873 two, and 11 three. Pair counts 2,459–3,077 per group; basis counts 2,459–4,972. This is exact arithmetic N, not a kernel theorem. Six Lean pilot jobs in run 48472881051 were in progress at the last inspection; no K claims for those jobs yet.

[Full preflight](1M-FULL-PREFLIGHT.json) · [reproduction code](full1m-preflight.js), source commit edaf51455e67d25fcccde798df55493e40fa76fd. Measured code-mode elapsed 7.648 seconds, not a Lean performance measurement. Fixed 100-group plan retained. [Live pilot run](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48472881051).
