# FM-06 authoritative research ledger
Updated 9 December 2026. Scope: candidate branch experiments/fm06-w07-formal-closure. Historical reports and receipts are immutable evidence at their original scope; this ledger supersedes their status prose, not their results. Update this file after each accepted gate; do not infer acceptance from commits, running jobs, or artifact upload alone.

## Evidence levels
C = classical derivation; N = exact integer/numerical computation with bounded scope; K = stock Lean source/axiom audit; R = identical serialized export accepted by stock Lean and independent con-ron; O = open. R is checker implementation independence, not third-party scientific replication. No unconditional GRH claim. All checked roots include definitions and controls, not necessarily distinct mathematical theorems.

## Current accepted frontier
| Wave | Status | Evidence / limitation |
|---|---|---|
| W03 | K/R | Inverse primitive-cost obstruction theorem, W06 roots. |
| W04 | N | 24 strict records through 100 billion, max 167; 88 extension shards, run 48247492748; 84,105,786,217 odd tests at 139. No full formal numerical certificate. |
| W05 | N | Random-generation audit, extended by W08/W10. |
| W06 | K/R | Five roots; run 48249963195; now included in 166-root replay. |
| W07 | R | 43 conductor/count/line roots; runs 48276342572 and 48277289764. Earlier 34-root checkpoint used downstream. |
| W08 | N | Exact quadratic census and M0 expectation 3886.7774 vs 190 at 97; causal explanation open. |
| W09 | C/N/O | Sharp conditional coefficient 2/log(3)^2; directed finite endpoint log checks through 1e11; conditional LLS tail log n >=58; seven inherited middle cells 6–12 require independent Arb replay, explicit formula audit and formalization. Finite envelope depends on W14. |
| W10 | C/N/R | Prospective holdout completed; M1 1812.9766, M2 117.3314, observed 330 at 97; wild lowering integrated in W07. Statistical decomposition remains open. |
| W11 | R | 11 pruning/composition roots; run 48282721813; downstream replay. |
| W12 | R | 20 modular-coordinate and rank roots; run 48289067981; downstream replay. |
| W13 | N | 2604 certificates, 7812 route evaluations, 0 disagreement, 8/8 corruption rejections; run 48287639280. |
| W14A–D.2 | R | 41 interpretation + 32 raw/bridge/smoke + 23 pilot roots; verified reference checker, 47 relevant pairs at n=3..63 cutoff 13, 6 positive and 15 negative controls, run 48355430805. Quadratic hypothesis explicit. |
| W14D.3 reference | K | 11 arithmetic/routing roots, 2187394ae1ef18ba5aad39c95bbec304f5b62408, run 48356987948. |
| W14D.3 integrated | K | 59 roots accepted, run 48362781450, source cc1f33b3ed90df372d5ee3f69871cee0d50b1de5. Whole and two adjacent blocks 3..63 accepted, corrupted/missing table and rank controls rejected, no-choice execution audit passed. Benchmarks and full domain still open. |
| W14E reference | K | 28 roots accepted, run 48363553222, 1226 unit witnesses, all positive n<=63 generate by cutoff 13 with no assumed quadratic exclusion. Primitive quadratic conductor and cost necessity proved. Scalable fundamental-discriminant/local-sign correspondence and enumeration remain open. |
| W14F reference | K | 32 roots accepted, run 48364532434. Exact six strict records and their least cutoffs through 63; 1226 upper unit words, six proper subgroup lower witnesses, six rejection controls. Abstract record envelope theorem accepts actual coverage and endpoint hypotheses. Full 100B coverage remains open. |

## Independent replay accepted
Run 48358433521, job 148497976265, workflow commit e14e414c1526131ed3d3d193a12c5639f1372c96, proof commit 9424678bb699c8aca2f156e9bec4880cdc001a38. 166 roots (5 W06, 34 W07, 11 W11, 20 W12, 96 W14). 394899080 bytes; 7309242 NDJSON records; SHA-256 3fb1c9314d669489b9fd54b6337ac295bf0abe8589af557bed63138db7411b87. Stock Lean accepted; con-ron accepted 57759 declarations (--verified). Artifact 16311333096, workflow-reported ZIP SHA-256 7893fbd186f8abe9bedb0416c5f806b99d27381b0f1ee271d39f34eddfc699cc. W07's other nine roots separately accepted in 43-root replay. 175 distinct audited roots independently replayed across these runs, plus 11 reference scaling and 59 integrated scaling roots = 245 audited declarations at the preceding checkpoint; plus 28 W14E reference roots = 273; plus 32 W14F reference roots = 305. No full-scale numerical proof.

## Ordered execution queue
1. W14D.3: integrated block proof and controls accepted; stage A matched-workload benchmark run 48365259754 (caps 64/512) started; run remaining matched workload benchmarks at fixed caps 64/512/20000, cutoffs 13/139; distinguish per-pair arithmetic from routing and storage. Establish exact global coverage, not extrapolated performance.
2. W14E: reference full-order pilot accepted. Complete scalable quadratic local coordinates, including 2-primary factors, and enumeration/exclusion route; use existing discriminant census as untrusted producer evidence.
3. W14F: exact small reference envelope accepted; connect actual large-domain accepted blocks, quadratic exclusions and endpoint lower/upper witnesses to strict records. Preserve 100B computational claim separately unless full formal coverage discharged.
4. W09: seven-cell replay and parity refinement running in pinned numerical preflight 48365600103 (code ci/w09, source b8f5e1bbe218567baeab4b2e5ab88f15c1f16aa7); inspect actual seven-cell verdict; inspect exact source/assumptions and parity refinement (odd parity prime-order implies order 2); review explicit formula convergence and constants, LLS tail and finite overlap. Formalize as feasible; separate conditional sharp theorem from GRH itself. Do not promote v9 until claim ledger supports it.
5. W08/W10: conductor-weighted vs unweighted survival, stratify by discriminant sign, conductor size, cost and suppression; freeze next predictor before disjoint holdout.
6. Post-Sernau: subpower low-harmonic and diagonal convolution; open analytic premise, distinct from conditional consequences.
7. Null-frame cost tightening; Paper II exact cutoff complexity; Paper III exporter fidelity; Paper IV prospective claim-adequacy study; full portable archive transfer and external specialist review.

## Publication and custody
W07 report and W11–W13 combined TeX/PDF/ZIP archived on candidate branch, author review pending. W14 consolidated report to incorporate independent replay, execution refinements, failed attempts, benchmark and formal coverage limits. The reference pipeline is accepted through 63; do not represent this as completion of the 100B numerical proof. No external deposit or canonical branch promotion authorized by this ledger. Earlier v8 187-page monograph remains unchanged. W09 companion requires specialist review and independent reproduction. Original Reviewer 2 partial recovery and portable bundle custody remain as documented in handoff. Durable artifact preservation beyond finite CI retention remains necessary.

## Routing
[Technical reports](reports/README.md) · [Historical W07–W09 report](continuation-2026-12-09/REPORT.md) · [W10](continuation-2026-12-09/W10/REPORT.md) · [W14D.2 accepted receipt](continuation-2026-12-09/W14D2-COMPUTABILITY-VERIFIED.md) · [W14D.3 candidate and accepted arithmetic receipt](continuation-2026-12-09/W14D3-BLOCK-REFINEMENT-CANDIDATE.md) · [benchmark protocol](continuation-2026-12-09/W14D3-KERNEL-BENCHMARK-PROTOCOL.md) · [handoff](handoff/README.md).
