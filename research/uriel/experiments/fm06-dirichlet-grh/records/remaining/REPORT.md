# The Last Three Finite Schedules

*FM-06 W03 closure edition · 2 December 2026*

Lean proved all three original Boolean checker equalities and their
soundness on `[131072,1048576)`. The proofs preserve all **2,136 original
blocks**. Both export checkers accepted the three field exports, each
under exactly `propext`, `Classical.choice` and `Quot.sound`. This
completes the original fifteen-field finite certificate.

| Chunk | Interval | Original blocks | Pointwise | Shared | Lean replay | Verified con-ron | Declarations |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | [131,072, 262,144) | 713 | 650 | 670 | 969.361 s | 914.576 s | 67,061 |
| 2 | [262,144, 524,288) | 712 | 637 | 647 | 959.543 s | 957.853 s | 67,889 |
| 3 | [524,288, 1,048,576) | 711 | 658 | 673 | 252.815 s | 244.897 s | 69,583 |

The exact three theorem types follow the pinned expression
`checkChunk 1024 10 lo hi = true`. The soundness theorems give
`LLS.Good2 q` on the original half-open intervals. Each export selects
the equality, the soundness theorem, the schedule acceptance proof,
and the axiom-free block count. The receipt records bind both checker
invocations to the same stream. [Full record audit](campaign-result.json) ·
[Reproduction](REPRODUCTION.md)

The source audit compared every regular file in the six pinned
upstream archives to its installed copy. All 9,847 archive members
matched. It also confirms all 198 entries in the prior Git-blob
source manifest. [Dependency source audit](evidence/regression/upstream-source-audit.json)

## The family proof and the CRT certificates

The three intervals have 35, 36 and 39 cutoff families. Their shared
divisor budgets leave 1,990 distinct generator cases. The 1,945
pointwise cases are a subset. The proof checks exact integer
comparison against the original family data and certifies all shared
exceptions. The raw shortlist keeps 1,789, 2,414 and 2,036 entries.
Repeated entries retain the exact checked list equality and use the
same Lean theorem for their distinct modulus and cutoff.

A lift uses checked words in the pinned small primes and extends
coverage by a coprime prime power. The highest cutoff is 384, so word
admissibility uses the verified guard up to 700. Earlier frontier
proofs are reused when the modulus, factor and residue list match.
All sixteen are present in the corresponding selected proof streams.

## Mathematical control at even prime powers

A separate control replaces the local certificate for each of
eighteen checkpointed even stages with an index-two order proof.
The largest local factor in this control is 512 at modulus 591,360.
Both checkers accepted all eighteen local statements. The export
has 37,731,276 bytes and verified con-ron accepted
9,392 declarations in 8.325 seconds.
The Lean export replay took 5.482 seconds. The main
field proofs retain the original measured checkpoint representations.
[Control inputs](half-order/half-order-test-inputs.json) · [Terminal receipts](evidence/half-order/)

The first half-order build hit Lean's recursion-depth limit at the
512-factor example. Increasing the depth limit allowed the same
order tests to elaborate. The candidate and the accepted run have
separate receipts. A prior uncompiled generation candidate repeated
lift declarations from duplicate sieve entries. The final renderer
deduplicates that lift input, while the checked sieve equalities keep
their exact list multiplicities. The source comparison found 17,783,
29,158 and 22,701 excess public declarations in the drafts. It
preserved every distinct public name and left all numeric sources
byte-identical. [Generator control](evidence/regression/deduplication-control.json)

## Conditional consequences and proof closure

The source substitution changes the three native-range branches of
the previous finite join. Lean prints only the three standard axioms
for the new finite join and for both conditional consequences. The
exact same-session reduction is **three native axioms to zero**.
The original analytic tail and the `Erdos985.DirichletLNonvanishingRightOfHalf`
premise remain in the conditional result. [Theorem readback](evidence/consumers/RemainingConsumers.log) ·
[Exact axiom delta](evidence/consumers/axiom-delta.json)

Both export checkers accepted the combined proof. It has 1,010,030,680 bytes and SHA-256 `257c937e031e15f7eea5664721fac0bb2b1b93fb25c0c48fa7dffb48e80bf651`. Lean took 3515.436 seconds. Verified con-ron accepted 347,891 declarations in 22208.648 seconds. The process counters give the following pre-exit lower bounds. For con-ron, observed CPU time was at least 15,571.988 core-seconds and the observed lifetime peak footprint was at least 36,832,406,072 bytes. For leanchecker, observed CPU time was at least 3,027.190 core-seconds and the observed lifetime peak footprint was at least 10,553,401,456 bytes. [Resource samples, timing method and reproduction](evidence/consumers/resources/) The original conditional export contained 598,805,484 bytes. The joined export is 411,225,196 bytes larger. It carries the new finite proofs and the selected final declarations. These totals measure complete streams with different proof roots. [Original export inventory](../baseline/evidence/proof-exports.json) [Combined proof receipts](evidence/consumers/)

During verified con-ron's chunk 4 calculations, a one-second macOS
process sample displayed a footprint of 23.7G and a peak to that time of
23.8G on the 24 GiB host. A second sample showed a current footprint
of 22.5G and an intervening peak of 27.1G. Three checker workers were
visible. These are the operating system's process footprint measurements.
They differ from resident-set size and do not establish a minimum memory
requirement. The table timings include work by other processes.
[Timestamped measurement](evidence/consumers/footprint.json)

The first concurrent attempt ended after verified con-ron reported 251,000 of
346,646 records at 5,332.704 seconds. Neither checker emitted a terminal
verdict in that attempt. For the recovery, the checkers read the same
hash-verified export sequentially from its beginning. Timings for the two
attempts are kept separately. The sequential attempt reached the identical named record at 2,501.515 seconds. The runs overlapped different workloads, so this timing comparison does not isolate the effect of concurrency. [Interrupted attempt](evidence/interrupted-combined/interruption.json)

The mathematical result concerns the selected pinned formalization.
The exact GRH-premise discharge and verified export of that wrapper
remain open. [Academic report, TeX and package](../../reports/Legacy%20Reports/README.md#the-last-three-finite-schedules)

## FM-06 handoff

| Workstream | Verified checkpoint and open obligation |
|---|---|
| W01 | Exact LLS and dependency pins, finite ranges, conditional statements and license observations are recorded. Some upstream packages still lack a confirmed redistribution grant. [Source and license audit](../baseline/report/PRIOR_ART.md) |
| W02 | The original conditional baseline and its replacements have build and axiom readbacks. The two GRH premise definitions agree by reduction. The exact provider Main transitively imports 149,395 project modules. The full provider theorem and the unmodified discharged wrapper remain open. [Provider evidence](provider-interface/README.md) · [Baseline](../baseline/report/BUILD_CLOSURE.md) |
| W03 | All fifteen original finite fields have standard-axiom certificates. This checkpoint adds the final 2,136 blocks and closes the native computations in both selected conditional declarations. |
| W04 | The witness domains and finite controls are recorded. The uniform sharp nonunit upper bound remains open. [Statement audit](../baseline/report/STATEMENT_CHALLENGE.md) |
| W05 | Both checkers accepted the conditional all-input adapter and cutoff interface. Refinement of the optimized executable and formal runtime bounds remain open. [Adapter record](../baseline/report/ADAPTER_AND_COMPLEXITY.md) |
| W06 | The prospective comparison protocol is recorded. Its matched workloads, implementation pins and hardware must be frozen before any scored runs. [Protocol](../baseline/protocols/W06_MATCHED_COMPUTE.md) |

Prioritize the exact W02 provider build and both wrapper replays. For
W05, the open refinement should connect the optimized implementation
to the existing all-input theorem. The sharp nonunit statement and
the matched-compute experiment each have separate acceptance criteria
in the linked records.
