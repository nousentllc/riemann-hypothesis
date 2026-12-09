# W14D.2 — computability repair accepted (2026-12-09)

Immutable verified source: 9424678bb699c8aca2f156e9bec4880cdc001a38. W14 workflow run 48355430805 and general checks run 48355431004 both completed with conclusion success. Kernel job 148487202571. Audit artifact 16309277495, ZIP SHA-256 (workflow-reported) b087a2954945d1fb6fce89d183bc609ef82f013270106bfc5c284352116fd06b. Generated TypedPilot.lean SHA-256 e7352ecd91a9673ea91cd4f4328445c22575c61d9ab5e9f6c5de5ff3b9317d13.

## Accepted results

- Original Interpretation.lean: unchanged 41 named roots, source blob 24a68421177212299c75d59ddb5e3d2976a59a25, SHA-256 b2ce61831b79c50c8aa319c375dc5eca0af0b329c23897fd4d90a9af8d48d5b2.
- Raw checker and bridge gate: 32 audited roots (8 raw definitions, 20 mathematical bridge declarations, 4 reduction smoke theorems). All computational definitions and smoke roots depend on propext or no axioms, not Classical.choice or sorryAx. Equivalence rawFullEquiv, soundness rawFullSound, and boundedGenerationFromRawCertificates accepted under the standard Lean axiom whitelist.
- TypedPilot: 23 accepted theorem roots: six positive controls, fifteen rejected corruptions, intervalAccepted and oddExclusion. All controls and intervalAccepted depend only on propext. oddExclusion uses the three standard Lean axioms. No sorryAx and no native_decide.
- Interval: n=3..63 inclusive, cutoff 13, every modulus factorization checked and all 47 relevant odd-order pairs accepted; 48 supplied pairs including the inactive extra. Stronger conservative route than the earlier 39 shape-routed checks. Missing modulus factorization and missing rank witness both rejected as whole-interval controls.
- Raw source SHA-256 from the successful audit:
  "RawArithmetic.lean": "dcaf8d5d8d6c9ae02bed79e42276cf4af6c78d3952cc7c42142bdf666962d02f",
  "RawBridge.lean": "f43118fb0ef013373cfbe795d75bb8d1cb2ccab59fb91e7368fcf87187f80faf",
  "RawSmoke.lean": "fde0b7a20bbf5d29fb5df6b049c008b1f8fb3ccf341f58de6a6921f6da8b3b99"

## Root cause and prevention

Historical failed runs remain immutable. Noncomputable Finsupp.single and dependent Eq.rec reductions are removed from the runtime path. Mathematical interpretation remains in a proof-only module. Explicit trial division replaces the library prime decision with a kernel-reducible, no-choice reference. Local smoke script ci/w14/verify_raw_smoke.sh runs the small proof gate in an existing pinned Lake workspace, and CI performs the same gate before rebuilding the proof stack. Local Lean was unavailable in this chat environment; the accepted checks were actually run on pinned CI.

## Remaining scope

This is the completed W14D.2 reference checker and small formal interval pilot, NOT a full numerical 100-billion proof. The conditional generation theorem retains the quadratic exclusion hypothesis. Scalable binary exponentiation/primality and table-driven routing, independent export replay, full-domain proof coverage, quadratic enumeration, and endpoint/record-envelope composition remain separate obligations. No canonical branch or manuscript promotion. Include this evidence in the combined W14 technical report.
