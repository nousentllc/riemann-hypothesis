# W14E.5 gate status

Candidate source: [symbols and shape](../../../ci/w14-quadratic-representation/RepresentationSymbols.lean), [recursive representation](../../../ci/w14-quadratic-representation/QuadraticGlobal.lean), [W06 cost integration](../../../ci/w14-quadratic-representation/QuadraticCost.lean), [protocol](../../../ci/w14-quadratic-representation/PROTOCOL.md). No K/R increment before terminal receipts. Scope boundaries in REPORT.md.

## First run — failed shared dependency

[Run 48435248442](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48435248442) source `e698f39038d0e8f2d98f13c53d729703b4a3de7b`. Symbols job 148772206005 reports one error: `signedIntegerMagnitude` negative-constructor case, goal `-1 + -↑a = Int.negSucc a` after simplification. Replace with definitional `rfl` before simplification. Other named readbacks are diagnostic, not accepted. Downstream global and cost depend on the module. Preserve failure and exact targets; no K/R update.

## Next composition source (staged, not yet judged)

[QuadraticIntegration.lean](../../../ci/w14-quadratic-integration/QuadraticIntegration.lean) imports the actual W14E necessary conductor theorem, uses the new signed representation and cost equality, and composes with the actual W14D.2 raw odd checker. It also proves cutoff transfer via the W06 cost equivalence, retaining the independent smaller quadratic cutoff. [Protocol](../../../ci/w14-quadratic-integration/PROTOCOL.md). This file has no execution receipt yet; do not infer acceptance.

## Second run — symbols accepted; global/cost elaboration failures

[Run 48435644356](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48435644356), repair source aba90622ef3f1dae5d8a0c55b418d003fefb87dc. Symbols job 148773614572 passed all 13 roots ([receipt](SYMBOLS-KERNEL-RECEIPT.json)); cumulative 400 K / 175 R. Global job 148773614214 failed because a binder q in a cast inferred ZMod rather than ℕ, and conductor equality lemma has implicit character. Cost job 148773614828 failed similarly, and complex unequal numerals required normalization. Repair annotations and tactics only. CRT all-residue evaluation printed standard axioms, but unaccepted global gate is not promoted. Cost dependency W06 built. No extra kernel claim from partial logs.

## Third run — repaired global and cost source

Source `79c20c30da44184c89145fceb9593177d4352f81`, [run 48436184877](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48436184877). Natural denominator types made explicit; principal-character conductor lemma uses implicit character argument; complex unequal numerals normalized. Do not increment roots until actual terminal receipts; symbol roots already counted once.

## Third run outcome — cost accepted; one global cast repair

[Run 48436184877](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48436184877) cost job 148775493944 passed 4 roots ([receipt](COST-KERNEL-RECEIPT.json)); symbol roots re-passed and are not recounted. Cumulative 404 K / 175 R. Global job 148775494208 had a single source error at line 49, the nondefinitional equality of the natural and integer cast in oddLocalRepresentation. Explicitly expose quadraticChar and rewrite Int.cast_natCast. The induction's partial axiom readbacks depend on the failed local lemma; no K increment for global yet. Integration CI staged in parallel, with successful compilation of global and cost modules required before its four declarations are judged.

## Fourth run — final global repair and integration gate

Source `b01a14e9956648e3407cc80c9a977dc313be6e18`: [representation run 48436877646](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48436877646) · [mixed-cutoff integration run 48436877854](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48436877854). Both submitted; no additional roots accepted until terminal audit. Integration recompiles the pinned W06/W07/W11/W12/W14 reference chain and the W14E.5 modules; exact symbol/cost source SHA-256 pinned, no alteration of earlier proof sources. Finite premises remain explicit.

## Final terminal receipts — accepted

Both final runs passed all jobs on source `b01a14e9956648e3407cc80c9a977dc313be6e18`. [Exact combined receipt](FINAL-KERNEL-RECEIPT.json) preserves all 31 distinct wave declarations, source and artifact hashes; the 13 symbol and 4 cost roots were already counted, hence only 14 new roots added to 404 = 418. Independent replay remains 175. Global and mixed-cutoff integration are accepted; all finite acceptance premises and independent replay remain open. CI artifact ZIP hashes are workflow-reported, not independently downloaded.

- symbols: 13 roots, job 148777911167, source SHA-256 `bd3004a21e45de6d1fc1fd41a817f3854ff84a53131e71d6956d7dcbe77bf178`, [artifact 16347724697](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48436877646/artifacts/16347724697).
- cost: 4 roots, job 148777910516, source SHA-256 `8aaa2a6b0a59f5cc0b29503312d2f17192d42215988e1380c7183fb6f0f6103a`, [artifact 16349008481](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48436877646/artifacts/16349008481).
- global: 10 roots, job 148777911050, source SHA-256 `7e25be6a45c9f7b9cfece017fb3d9ec2ec54a89f805eec8c41e54fd0f10c4603`, [artifact 16350082627](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48436877646/artifacts/16350082627).
- integration: 4 roots, job 148777911080, source SHA-256 `2f506800ed0d71fa7a4bd861342ffc07f3f69ee7f265e2eeba187efcb9053981`, [artifact 16350716271](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48436877854/artifacts/16350716271).
