# W09 weighted logarithmic budget: sharp-bound continuation

Research checkpoint, 10 December 2026 (America/Detroit). New exact terminal arithmetic and written argument, with uncompiled Lean source candidates. No publication, new GRH theorem, or kernel acceptance is claimed.

## Recovered state

The sealed `FM06_W09_Sharp_Bound_v0.4.0_Source_and_Evidence.zip` (53,208,888 bytes, SHA-256 `93853047e4dfc75e744da9cf8641f8ccd8a079244ce88faf4cf469436f250406`) was retrieved from the Library. All 993 manifest-listed members, including the curation inventory, and the ZIP CRCs verified afresh. The four principal papers total 114 pages (W09 28, W14 31, W08/W10 unchanged 24, synthesis 31). The existing internal resolution review describes a complete conventional conditional computer-assisted proof. Its analytic derivation has not been subjected to a new independent referee review in this checkpoint. The exact target still open in Lean is `Erdos985.DirichletLNonvanishingRightOfHalf → FM06.W09.Global.MiddlePremises` at accepted research pin `c5ae4447953ae134066a84fc8ae36ff696061cf8`.

The two previously accepted proof streams were freshly decompressed and checked, not rerun: integer gate 1,368,017 bytes, SHA-256 `ff1c37ef03e887ade181d0b606bcb43f89f9158352399397dfd80fc022a41173`; real threshold lemmas 32,240,156 bytes, SHA-256 `99bafd9e687523b3cfb96b3185eee0b46fc3a7a94c34b13f767d4f87f9f002a9`. Their earlier dual-checker receipts retain their original scopes. All three million-domain replay attempts remain incomplete; no replay was restarted. The earlier interrupted v0.4.0 Git publication branch was not visible in the repository branch inventory during recovery. The full v0.4.0 ZIP remains in the Library, not asserted to have been transferred to Git in this checkpoint.

## Alternative to primorial cardinality

In the recovered analytic proof, let J be the disjoint union of the charged conductor primes and the small primes outside the conductor dividing m. Every p in J divides positive m; distinctness gives the product of J divides m, and hence sum(log p) <= log m <= L1. This is also an immediate specialization of the existing `conductorLogBudget` with conductor 1 and set J. No primorial comparison is necessary if the cost envelope consumes this budget directly.

Let U be the complete small-prime universe, b(p) the real maximum cost in equation (12) of the recovered analytic note, and c(p)/D its archived upper enclosure. Set S=10^6 and D=S^2=10^12. For each prime p define r=min(p,31), q=floor(log2(r)), and

    w(p) = floor(S * [2q/3 + 2(r-2^q)/(r+2^q)]).

The logarithm bound follows from log(2)>=2/3 and log(t)>=2(t-1)/(t+1) for t>=1. The second inequality follows by integrating the derivative of log(t)-2(t-1)/(t+1), namely (t-1)^2/[t(t+1)^2]>=0, from 1 to t. Since r<=p and r/2^q>=1, w(p)/S<=log p. The cap means only eleven prime inputs p<=31 are needed. A monotone step-table extension is used in the candidate Lean integer gate; it agrees with the formula at every prime and its lower-bound proof also works for composite inputs >=2. The existing stronger atanh enclosure and log2 bounds are sufficient to prove all eleven rational inequalities, without needing to formalize a new logarithm series.

Set B=ceil(S*L1), and choose any nonnegative integer lambda. The valid terminal bound is

    A = lambda*B + sum_{p in U} (c(p)-lambda*w(p))_+
    sum_{p in J} b(p) <= A/D.

Indeed c(p) <= lambda*w(p) + (c(p)-lambda*w(p))_+; sum and use sum_{p in J} w(p)<=B and enlarge the nonnegative excess sum to U. Division by positive D gives the result. This proves a dual bound for every subset satisfying the logarithmic budget, not an assertion about an optimal subset. The multiplier search is only a discovery heuristic and is absent from the fixed-input validation logic. The same archived lower enclosures l_even/D and l_odd/D are compared with A/D. Every strict comparison holds. We preserve both routes: the original cardinality route has larger margins overall; the alternative eliminates its primorial-cardinality construction.

## Executed controls

`verify_weighted_budget.py` generated the candidate multipliers and integer receipts, then reran with `--fixed weighted-budget.json` to validate the same exact receipts without optimizing. The two JSON outputs were byte-identical. It checked all 12 literal middle-cell interfaces and 2,728 ordered prime-cost rows using an independent sieve. Both parities pass for every cell. Minimum even margin 15.233423137300; minimum odd margin 1.209748580324. Mutation controls rejected an altered multiplier with a stale receipt, an omitted prime row, and a nonpositive odd margin. All arithmetic is exact; this work does not re-enclose the transcendental costs or rerun the archived Arb implementation. Use the frozen original archive and manifest as the input trust boundary. The comparison is conditional on the soundness of the existing real enclosures, not a new complete formal theorem.

```
python verify_weighted_budget.py /path/to/extracted/FM06_W09_Sharp_Bound_v0.4.0 --fixed weighted-budget.json --output recheck.json
cmp weighted-budget.json recheck.json
```

`W09WeightedInteger.lean` reuses the existing literal cell records and proposes 12 `decide` roots (three facts per cell). `W09WeightedBudget.lean` proposes the real dual inequality, scaled excess conversion, strict contradiction, and eleven log bounds plus the universal lookup-table interpretation. These are source candidates only: this container has no matching Lean/Mathlib executable environment. Build them against Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, and the exact accepted dependencies, not against the unrelated repository default toolchain without validation. Preserve compile errors and do not label the source accepted until the roots compile and have their actual dependencies audited.

## Remaining construction

1. Compile the small weighted integer gate and generic real/log adapters; extract and independently replay their exact proof bytes where feasible.
2. Prove complete row-to-prime Finset binding and scaled integer aggregate identity. Use `conductorLogBudget` at conductor 1 for the union J and the exact log lookup lower bounds. This replaces the original primorial/cardinality branch. The weighted envelope is a consumer of explicit cost and budget hypotheses, not a proof of them.
3. Complete the principal weighted explicit formula and the completed-versus-uncompleted derivative reflection adapters. Prove own-character quantitative normalization using the accepted APIs; verify the principal polynomial factors. Assemble the real defect inequality with the all-prime decomposition and phase bound.
4. Prove the real soundness of every archived cost and parity lower enclosure, or produce new verified intervals compatible with the chosen multipliers. If replacing the enclosures, regenerate and verify both terminal routes rather than assume preserved margins. Build all twelve actual `MiddlePremises` fields and connect the existing global consumer. No `sorry`, new axioms, or disguised middle premise.
5. Keep the million-domain replay a separate assurance task. No new large replay until a bounded resource plan or appropriate execution environment is available.

Publication review remains a separate lane. W14 v0.4.0 is newer than the 30-page v0.3.0 paper in the Work handoff; W08/W10 is unchanged. Tell Work to reconcile the newer W14 version and its conditional-classical versus formal status. Do not treat this new terminal arithmetic as a completed external review or change the publication claims without further review.
