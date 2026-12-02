# FM-06 · Dirichlet GRH consequence closure

This human–AI research project studies the finite computations in the pinned LLS proofs of a conditional Bach subgroup bound and Miller primality statement. It verifies the original finite checker fields for chunks 4 through 14 under Lean's three standard axioms. The joined interval is `[2^20, 2^2500)`.

**Chunks 4–10.** Both export checkers accepted seven original fields containing 3,555 scheduled blocks. Bach and Miller now retain four native-computation axioms for chunks 0–3 and the explicit Dirichlet nonvanishing premise. Lean also verified modular-order certificates for the 13 largest local searches in chunk 4. [Chunks 5–10](records/lower/REPORT.md) · [Chunk 4 and the order certificates](records/chunk4/REPORT.md)

**Chunk 0.** Both export checkers accepted the compact proof through 1,024, all 1,024 original blocks in `[1024,2048)`, the next 854 original blocks in `[2048,4098)`, another 778 in `[4098,8195)`, and the standalone certificates for `[32771,32803)` and `[123861,126539)`. A further 242 original blocks in `[8195,10245)` passed both checkers. Both checkers then accepted all 501 original blocks in `[10245,16389)`. Both checkers then accepted the 426 original blocks in `[16389,24580)`. Both checkers accepted the 301-block export linking the new interval `[24580,32771)` to the verified block `[32771,32803)`. Both checkers accepted the composed exports through 49,169, 65,595 and 98,385. The latest one certifies 418 new blocks and extends the contiguous proof to 6,283 original blocks. Verified con-ron also completed the separate direct Darwin replay through 1,024. [From Singleton Budgets to Prime-Power Certificates](records/chunk0/REPORT.md)

**Earlier chunk 11 checkpoint.** The certificate covers all 711 original blocks. Two moduli, 35,225,190 and 38,798,760, exceeded their exact divisor budgets. Lean proved that the original generator search succeeds at both. Each conditional application now retains eleven native axioms, for chunks 0–10, and its explicit Dirichlet nonvanishing premise. Both export checkers accepted the original finite field. Lean accepted the conditional applications, and verified con-ron identified the first retained native axiom. [Chunk 11 theorem statements](records/chunk11/Closed11.log) · [Axiom differences](records/chunk11/axiom-delta.json)

The full academic reports explain the divisor sieve, certificate construction, replay failures, exact verifier results and the modular-order pilots. [Academic editions, editable sources and packages](reports/README.md)

## Research timeline

| Milestone | Evidence |
|---|---|
| Exact dependency recovery, statement audit and baseline | [Dependency pins and license observations](records/baseline/evidence/dependency-license-manifest.json) · [Exact statement manifest](records/baseline/evidence/statement-manifest.json) · [Baseline proof and build receipts](records/baseline/report/BUILD_CLOSURE.md) |
| Small finite certificates | [Modulus 8](records/block8/README.md) · [Analytic singleton and first width-two block](records/analytic/REPORT.md) |
| Chunk 12 | [711 original blocks and four uniform runs](records/uniform/REPORT.md) |
| Chunk 14 | [Original schedule and shorter proof over thirteen intervals](records/dyadic/REPORT.md) |
| Chunk 13 | [835 original blocks and the split at 139,686,483](records/chunk13/REPORT.md) |
| Chunk 0 | [Singleton interval, CRT refinement, and frontier](records/chunk0/REPORT.md) |
| Earlier factor-budget survey | [12,981 scheduled rows across chunks 0–11](records/factor-scout/factor-rows.csv) |
| Chunk 11 | [Original 711 blocks, two generation fallbacks and the general search characterization](records/chunk11/REPORT.md) |

## Research status

- **W01.** The pinned Ankeny and Miller sources were recovered at their exact commits. The acquisition record retains the alternative public source and the failed original locations. [Source audit](records/baseline/report/PRIOR_ART.md)
- **W02.** The conditional statements were built, exported and checked. A complete GRH-provider build and the discharged export remain open. [Build closure](records/baseline/report/BUILD_CLOSURE.md)
- **W03.** Eleven original fields use standard-axiom proofs. Chunks 0–3 remain. [Checker matrix](reproduction/export-matrix.csv)
- **W04.** The witness-domain comparison preserves Bach's two constants, the sharp nonunit lower-bound example and the 1,998 finite subgroup controls. A uniform sharp nonunit bound remains open. [Statement audit](records/baseline/report/STATEMENT_CHALLENGE.md)
- **W05.** The conditional all-input Lean adapter and the exact-cutoff interface were independently replayed. The executable comparison covers 20,002 verdicts. Refinement of the optimized Python implementation remains open. [Adapter and complexity](records/baseline/report/ADAPTER_AND_COMPLEXITY.md)
- **W06.** A prospective matched-compute protocol records the comparison. Its scored runs remain open. [Protocol](records/baseline/protocols/W06_MATCHED_COMPUTE.md)

This public edition contains authored Lean and Python sources, witness inputs, reports and measured results. Its verification receipts identify historical proof streams by SHA-256. A source build generates streams locally using the pinned upstream inputs. [Named technical reports](reports/README.md) · [Reproduction guide](reproduction/README.md) · [File checksums](SHA256SUMS)
