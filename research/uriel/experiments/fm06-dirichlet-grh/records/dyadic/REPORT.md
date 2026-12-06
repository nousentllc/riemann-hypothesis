# W03 technical addendum · final finite field

The local proof removes the original chunk-14 native axiom from both GRH-conditional consumers. Cumulative native dependencies are 13 after the earlier chunk-12 substitution, against 15 in the pinned source. The two finite proof routes and the downstream assumption lists are recorded in the [complete report](../../reports/Legacy%20Reports/FM06-Bridging-the-Finite-Range.pdf) and [results](results.json).

## What the kernel checked

The adaptive proof certifies every integer modulus in $[2^{100},2^{2776})$. Its thirteen applications of the upstream interval-soundness theorem include the final finite field through $2^{2500}$ and overlap the existing analytic tail beyond that point. At each left exponent $i$ the proof establishes an equivalence for **every** natural right exponent $j$. The exact upstream block checker accepts the pair precisely when $j$ is at or below the recorded cutoff. Positive slope and the signs at two adjacent endpoints establish this boundary. Rejected endpoints describe the certificate's domain of applicability. [Boundary proof](Boundary.lean) · [Full adaptive proof](Cover.lean)

A separate proof certifies the exact upstream Boolean `LLS.Check.checkChunk 64 0 (2^100) (2^2500) = true` and its quantified consequence. For each of 2,400 blocks the certificate supplies an integer floor and a base-two logarithm bin. A soundness lemma checks integer power inequalities, the rational square-root bounds, side conditions, the fifteen-prime budget, and strict positivity. The recurrence proof establishes that the accepted rows follow the pinned schedule. Row modules above the first 800 use a smaller import tree. The final proof connects the two evaluators by definitional equality in each row and by induction on their lists. [Schedule construction](Schedule.lean) · [Assembly](OriginalSchedule.lean)

The closed roots print exactly `propext`, `Classical.choice`, and `Quot.sound`. The downstream export uses the adaptive proof for the final interval and the prior exact field for chunk 12. An audit compared the full lists of axiom names on both conclusions. The remaining native names belong to chunks 0–11 and 13. Both conclusions continue to require `Erdos985.DirichletLNonvanishingRightOfHalf`. [Theorem types](Consumers.lean) · [Axiom difference](axiom-delta.json) · [Original pin and binary hashes](preflight.json)

## Export replay

| Roots | Export bytes | Verified con-ron | Lean default kernel |
|---|---:|---|---|
| Adaptive cover and 13 thresholds | 265,939,128 | 42,526 declarations accepted, 47.8 s | Accepted, 37.2 s |
| Exact original field and consequence | 267,725,477 | 43,384 declarations accepted, 205.6 s | Accepted, 288.9 s |
| Conditional Bach and Miller | 627,407,618 | Declined at retained native axiom for chunk 0 (exit 2), 19.7 s | Accepted, 540.5 s |

The closed exports use independent root sets. The consumer export also records the exact native-axiom refusal and declaration position. Individual timing receipts give wall time, cumulative child CPU time including the Lake path query, and peak resident memory. The adaptive checker used one con-ron worker and the original-schedule checker used three. Processes overlapped. Group totals add per-process measurements. The export sizes include transitive declarations. The [module inventory](proof-sizes.csv) gives separate source and compiled-object byte counts and hashes. [Timed commands](run-inventory.csv) · [Export SHA-256 values](results.json)

## Numerical exploration and controls

The original executable reproduced the exact translation's cutoffs, side flags and uniform passes on all 2,400 rows. The measured smallest scheduled margin is at exponent 100. The shortest-path calculation used every anchor on this dyadic grid and found 13 blocks necessary and sufficient. This minimality result is an exact computational comparison over the stated class. The independent Lean threshold theorem applies to each of the thirteen selected anchors. [Row data](schedule.csv) · [Frontier](audit.json) · [Upstream observations](Observe.log)

For chunk 13, 834 of 835 uniform budgets pass at the original endpoints. Both programs found that the first scheduled block can be split at 139686483. Starting from 134217728, that endpoint passes and its successor fails. Both subintervals of the proposed split pass the uniform test. These are executable observations. The original full Boolean retains its native proof. The next task is to certify both positive subintervals with their finite Cesàro sums, then close the remaining 834 blocks. A drop-in Boolean replacement would also have to prove the original first block through its fallback. [Next-field data](scout13.csv) · [Cross-check](scout13.json)

The development records retain an initial rewrite failure and a conditional build that still selected the upstream final field. The axiom-difference assertion caught the latter even though it compiled. A first attempt at the final Boolean conjunction also failed elaboration. Its log contained a provisional theorem with `sorryAx`; the nonzero build exit prevented export. The corrected case split directly calls the new quantified proof. The independent kernel rejected the downstream export exactly at the remaining native assumption. [Development evidence](development)

## Reproduce

Run the following commands from the FM-06 experiment directory. Use Python 3.11 or later, the pinned Darwin arm64 tools and a new replay directory. Environment variables identify the existing built LLS tree and previous chunk-12 build. To build chunk 12 from its recorded sources, use the earlier [replay script](../uniform/replay_chunk.py). For only the two new closed formal roots, omit the `--chunk12` option.

```sh
python3 records/dyadic/replay.py --bin "$FM06_BIN" --lls "$FM06_LLS_CHECKOUT" \
  --records records --work /tmp/fm06-new-source-replay --chunk12 "$FM06_CHUNK12_BUILD"
```

The source replay regenerates the witnesses and scheduled modules and compares their bytes with the recorded files. The `--regenerate-only` option stops after regenerating and comparing sources, row data and native observations. The toolchain and source preflight enforces the baseline byte hashes. Each full replay builds the proofs and checks their declaration closures before exporting and rechecking them. The root and proof dependencies determine the conclusions.

The [export matrix](../../reproduction/export-matrix.csv) records the historical checker targets and hashes.


See the [dependency and license audit](../baseline/evidence/dependency-license-manifest.json) for the upstream pins.
