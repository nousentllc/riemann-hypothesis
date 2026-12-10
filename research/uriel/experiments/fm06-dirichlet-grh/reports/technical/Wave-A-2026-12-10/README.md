# FM-06 Wave A closure

10 December 2026. Scope follows the accepted formal review of candidate a96e7937bb8ec22c4e63a8d7f2824393c7b9436b. Wave A repairs and validates the existing proof jobs, manuscript statements, numerical entry points and evidence records. It preserves the original twelve-cell numerical control and the current publication identities.

## Acceptance register

| Item | Terminal evidence | Exact scope and remaining limit |
| --- | --- | --- |
| Uniform tail | Run [48503302721](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48503302721), job 149002762409. [Root receipt](UNIFORM-TAIL-KERNEL.json). | 37 named declarations checked in stock Lean. The mathematical LLS implication and GRH hypotheses remain external. |
| Global envelope | Run [48503302733](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48503302733), job 149002763266. [Root receipt](GLOBAL-KERNEL.json). | 27 named declarations checked in stock Lean. globalSharp retains FinitePremise, MiddlePremises, LLSOutside and TailArithmetic. |
| Separate lower witness | Same run, independent job 149002762651. [Root receipt](LOWER-KERNEL.json). | Three named declarations. Any universal weak coefficient is at least 2/(log 3)^2. These three names are included in the global 27. |
| Audit controls | [Regression receipt](AUDIT-REGRESSIONS.json). | 17 test cases in each of three modes, with normal and optimized Python. All 102 auditor subprocess checks passed. Lean source hashes match the first accepted repaired builds. |
| Directed numerical replay | Run [48500651109](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48500651109), job 148993834486. [Receipt](DIRECTED-REPLAY.json). | Original twelve-cell output is byte-identical. All 25 malformed or changed inputs rejected for the expected reason. Both phase counterexamples reproduced. |
| W09 working revision | [Version directory](../../research-synthesis-v0.2.1-w09/README.md). | Corrected 18-page paper, editable source and executable checks. The original scientific cutoff is 9 December, with a dated 10 December correction. This is an author-review working revision. |
| Accepted-job preservation | Run [48504170831](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48504170831). [Receipt](ACCEPTED-JOB-CUSTODY.json). | Ten exact original job ZIPs, 128478228 bytes, including the first repaired builds and the final strengthened audits. Original SHA-256, CRC, required members and draft readbacks passed. |
| Production archive and retrieval | Custody runs 48503146821 and 48509378923 preserved 100 exact source ZIPs totaling 21,046,042,081 bytes. Fresh restorations 48505669403 and 48509901554 verified all ZIPs and twenty trusted manifests in two disjoint snapshots of 86 and 14 batches. Their union is exactly batches 0 through 99, with 100 unique original jobs, artifacts and release assets. Ten additional accepted-job ZIPs also passed preservation and readback in run 48504170831. | [Trusted custody receipts](PRODUCTION-CUSTODY-RECEIPTS.json), [fresh restore receipt](RESTORE-RECEIPT.json) and [first restored snapshot](RESTORED-SNAPSHOT.json), [final custody receipts](PRODUCTION-FINAL-CUSTODY-RECEIPTS.json), [final restored snapshot](FINAL-RESTORED-SNAPSHOT.json) and [100-batch coverage receipt](CUSTODY-COVERAGE.json) define the accepted archival scope. Preserving bytes creates no aggregate proof or independent-kernel acceptance. |
| Existing production and replay | All 100 production batch jobs and the original producer run completed successfully. Both archival snapshots together cover all 100 original artifacts, with no remaining producer archive backlog. The full aggregate theorem remains open. Million-domain independent replay 48485977874 remains running. No R acceptance is inferred. | These pre-existing campaigns retain their separate acceptance criteria. Full100 assembly and new independent replay remain outside Wave A. |

## Mathematical correction

The revised paper defines the unrestricted phase supremum Q_all separately from the quadratic maximum Q_2. The latter is 2 times the sum of C_{p,j} over odd j, and Q_2 ≤ Q_all ≤ 2F. Every conductor-saving and top-k step uses the bound appropriate to the actual character class.

The first counterexample uses original cell 1, prime 11 and angle pi/2. Its unrestricted contribution exceeds the quadratic value by an interval contained in (0.261878868144, 0.261878868145). The second uses original cell 11, prime 23 and angle 2pi/3, with excess in (1.275885989239, 1.275885989240). The manuscript checks them at both 256 and 384 bits. A separate directed-integer implementation reproduces the enclosing rational intervals.

The correction is propagated through Sections 4, 4.1, 5, 8.5 and 9.5, Proposition 8.1 and the claim ledger. It also states the proper-subgroup quantifier and the positive ordered endpoint and x > 1 requirements. The original twelve interval outputs, 336 historical tail checks, 22899 direct finite moduli and 82020 rank comparisons reproduce. The PDF rebuild is byte-identical under the recorded toolchain. The existing v0.2.0 four-paper collection, v8 monograph and deposited v7 remain unchanged.

## Recovery and preservation

The production selector binds each batch to its effective successful job attempt, source commit, artifact ID, original name and SHA-256. It refuses ambiguous or missing identities and does not silently use an earlier success after a newer failed attempt. Full100 recovery still requires complete upstream success.

The archive operation appends to the existing unpublished draft. It preserves exact original ZIP bytes and refuses name/content conflicts. The restoration helper retrieves manifests using their trusted IDs and hashes, then checks original archive digests, CRC, partition, batch verdicts, group verdicts and compiled-module inventory. Its verify-only mode releases each ZIP after checking it to bound disk usage. The first snapshot contains batches 0 through 78 and batches 80, 81, 82, 84, 85, 86 and 88. Once production became terminal, the second snapshot preserved exactly its fourteen-batch complement. The two fresh restores together cover every original batch exactly once. [Full coverage receipt](CUSTODY-COVERAGE.json). [Operational procedure](../../../ci/w14d10-streamed-assembly/CUSTODY.md).

The nine production-selection and download tests, six complement-selection tests and twelve restoration tests passed. Mocked rejection tests and actual retrieval have separate receipts. The archive retains the proof evidence for later replay. It does not itself repeat a Lean or con-ron proof check.

## Reconciled records

The root research ledger, synthesis register, report index, handoff, roadmap, historical W09 audit, local W09/D.9/D.10/G.3/H records and repository indexes are reconciled to this checkpoint. The 18 later endpoint replay roots are recorded separately from the historical 175 replay-root and 458-interface inventories. W14E.3 recursive coverage and its matched benchmark remain visible as a deferred alternative. Completed quadratic gates are removed from the current queue.

The [verbatim baseline ledger](BASELINE-RESEARCH-LEDGER.txt) is unchanged. Its SHA-256 is a3db4c689ee8e5222a170ea8f157f3bc5089ac8dfc547323f89c7e465ce58ed0. For its relative links, use the [original immutable location](https://github.com/nousentllc/riemann-hypothesis/blob/a96e7937bb8ec22c4e63a8d7f2824393c7b9436b/research/uriel/experiments/fm06-dirichlet-grh/RESEARCH-LEDGER.md).

## Implementation failures retained

[Implementation history](IMPLEMENTATION-HISTORY.json) records the intermediate attempts. The first repaired global build exposed an over-escaped audit expression. Its source proof compiled, and the corrected audit then passed. The initial production archive attempt used a media type rejected by the Actions download endpoint. It failed before upload. Endpoint-specific headers corrected the transfer, and the revised live archives passed readback. One pending archive run was superseded before execution when the corrected production run entered their former shared concurrency group. Separate groups now allow disjoint archive writers to proceed independently. The initial fresh restore also exposed a draft-read permission restriction. Its read-only token received HTTP 403 before retrieval. The corrected job uses job-scoped draft access while its restoration code performs only GET requests and temporary local writes.

The final accepted records use successful terminal jobs. [First repaired kernel receipts](INITIAL-KERNEL-RECEIPTS.json) remain available alongside the final stronger audits. No failed job is counted as acceptance.

## Remaining mathematical work

1. Measure full100 import resource use for the completed 100-batch campaign and derive completeOdd in a compatible import environment. Bind it to OddPremise and finiteSharpFromOdd to produce FinitePremise.
2. Derive all twelve MiddlePremises from generation failure, the primitive annihilator, explicit formula, conductor saving and the exact numerical inequalities. Retain the proper quantifiers and character restrictions.
3. Either keep LLSOutside as an explicit mathematical input or prove the implication from the precise GRH hypotheses. Join the accepted tail arithmetic to the required TailArithmetic interface.
4. Assemble the final universal bound, connect it to coefficientLower and prove the equality and strictness statements at their intended domains. Export actual final proof bytes for independent replay.
5. Freeze any 27-cell alternative separately, with its own protocol and comparison. It has not replaced the original certificate.

Observation cutoff is 10 December 2026, 04:03:28 EST. The accepted sources and job results are immutable checkpoints. The original production campaign is terminal. The independently running million-domain replay may advance after that observation.
