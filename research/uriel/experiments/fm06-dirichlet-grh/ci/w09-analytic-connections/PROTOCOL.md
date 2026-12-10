# W09 analytic connection study

Status: staged source protocol; no Lean acceptance is asserted by this file.

## Targets and hypotheses

The exact six roots are in targets.txt. Three roots prove elementary conductor/logarithm inequalities. One converts LLS's prime-and-coprimality witness to the existing W09 unit-witness representation. One is the upstream LLS theorem. The last composes that theorem with the representation adapter.

H1: the six roots compile in the existing Lean 4.35 / Mathlib 56a005 environment with the three standard axioms. H2: first-use modules outside the earlier consumer require further API compatibility repairs. H3: the candidate arithmetic or interface contains a genuine statement/proof mismatch. Compile failure is classified from its diagnostic; no status upgrade follows merely from preparing the sources.

## Exact inputs

The W04 base is reconstructed at 107a1194d4f48458a66340935fb889d03b13ab09 and uses the already accepted explicit-subgroup repair. The three W09 envelope inputs match the 100-batch acceptance sources. Upstream LLS is pinned at 649ccd812871bba1c41e7a9783ac267d4bdce574. source-map.json gives each of the 139 upstream module blob identities and SHA-256 digests.

The historical4.35 compatibility package was recovered from the exact v8 Git archive in run48528340139 (source e84d764d6a9e6862605325618db32477393b986b). That recovery establishes byte identity, not new proof acceptance. The preparation applies only the14 historical hunks relevant to this cone, checks their outputs against the accepted package, and copies its exact NonvanishingCompat.lean shim.98 source modules match the older consumer;41 modules and the exact Thm11 root require this fresh4.35 build. The first139-module import inventory includes the36 vendored PNT modules and has no unresolved project imports.

## Semantic boundary

The bridge concludes:
`Erdos985.DirichletLNonvanishingRightOfHalf → FM06.W09.Global.LLSOutside`.

The premise is exactly:
`∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0`.

This study does not import a GRH provider. Its accepted outcome would replace the explicit LLSOutside input with this exact analytic proposition. MiddlePremises remains open: the new conductor lemmas neither establish the smoothed explicit formula nor the twelve cell exclusions. The 27-cell numerical study is separate.

## Gates

Source archives and all selected source files must match their exact identities. The historical patch must apply with zero fuzz and all14 resulting hashes must match. The dependency-aware build must accept W09AnalyticAudit with no failed or blocked modules. Every named root must have a type readback, a unique axiom report, and a nonempty compiled module; only propext, Classical.choice, and Quot.sound are permitted. Errors and admitted proofs fail. Informational warnings are retained. Ten mutation/control checks exercise the auditor.

The artifacts preserve source bytes, patch identity, compiler and per-module logs, timing, type/axiom output, and compiled files. This is a stock Lean compilation and axiom gate. It is not independent replay of an exported proof stream.

## First attempt and verified partial reuse

Run 48530310104, source 2451cb8332fa5877488ab29cd307f8dbdad1cc41, compiled 147 of 149 source modules. The exact upstream LLS theorem and both adapters have successful type and axiom readbacks with the three standard axioms. The conductor source failed two Nat-product to Real-product coercion steps; consequently the six-root audit module remained pending. The combined study was rejected. REPAIR-01.json records the assumption-preserving explicit-cast repair; all theorem statements and audit rules are unchanged.

The next LLS job authenticates artifact 16400170201 (48,525,041 bytes, SHA256 07555ab9c5fe219c1d93b5353097217aa45ca27c58dfe90b02b997c2efd962fc) and reuses only its successful modules whose exact source hash matches the newly reconstructed source, whose compiler flags and version match, and whose project dependencies are also reused. The dependency manifest must agree exactly. Every reused object and companion file is hashed, with the old successful source/build record retained in seed.json. The final W09AnalyticAudit module must compile afresh. The independent conductor job also recompiles the repaired source afresh.

The original run did not record compiler-binary or external-cache object hashes. Reuse therefore establishes identity of the authenticated producer artifact, Lean release/version/flags, and dependency source manifest. It does not claim stronger binary identity or independent proof replay. The exact prior ZIP is kept outside the new artifact output directory; its GitHub metadata, digests, reused sources/logs/objects, and per-object provenance remain in the new receipt. Nine adversarial controls exercise artifact, compiler, dependency, source/build, diagnostic, object-presence, and dependency-closure checks. A local dry run on the actual artifact selected 147 modules and 219 object files, leaving only W09ConductorSaving and W09AnalyticAudit to compile.

## Type-header recognizer repair

Run 48533010352 at source 2851e7660de9590a56d4ff70ce5ee11be7ca0307 compiled all149 modules. Both jobs then failed the receipt parser because obstructionCostLogBudget begins with implicit binders `{f n y : Nat}`. The parser had recognized only a colon or explicit parentheses. REPAIR-02.json records the failure and retained artifact identities. No Lean source, statement, proof, or allowed axiom changed. The corrected parser recognizes colon, `(`, `{`, or `[` after the exact root name; missing or duplicate type/axiom records still fail. Seven additional controls cover the binder forms and strict rejection boundaries, bringing the receipt auditor to17 controls. The next run still reuses only the original147 validated modules and freshly compiles the conductor and six-root audit.
