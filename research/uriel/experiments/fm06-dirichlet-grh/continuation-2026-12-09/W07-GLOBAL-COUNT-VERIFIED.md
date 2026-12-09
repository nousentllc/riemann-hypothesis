# W07 exact global count — verified checkpoint

Immutable verified source: 448121ad0e29a5a77983471d1b3dc7456d7f6ae0. Pinned Lean 4.35.0, mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
- Run: https://github.com/nousentllc/riemann-hypothesis/actions/runs/48274714523
- Artifact: https://github.com/nousentllc/riemann-hypothesis/actions/runs/48274714523/artifacts/16269432303
- Artifact SHA-256 (workflow reported): ae2140b02a9bbe621a673d2a3ccb5c3e12dd8905245179d061a4cce157b95aef
- Source blob 68dba3d957f0f81198152d047c25669e85f87409; SHA-256 da9a2e0a4bb89d21785bd59ccbfae69180bfd31b154dc458f8c316cab9ebb04c.
- Audit blob 68eade1dc61b436d08244849ecdca00a4fb896d1; SHA-256 67af6ebaccf97bb62e4f0d6c8a1d3b0d025a6021b5fe9335123c415fd1c26157.
- 34/34 targets accepted, all axioms within the standard whitelist; 8/8 negative-control tests passed. This verifies the factorization-product formula for all positive n>1 and odd prime order l. It is not an independent export replay.

The subsequent 43-target candidate d297ab93ffe36ad93093d281057bd9d7a302a74f attempts the explicit power count and line quotient. Its source check is separate. The new replay workflow freezes the verified 34-root source, exports only its named dependency-closed roots, checks proof-bearing records and axioms, then checks the same bytes with stock leanchecker and release-bundled con-ron in verified mode. A missing checker, failure, root mismatch or hash mismatch fails the replay; no independent acceptance is claimed in advance. Retained artifacts contain receipts rather than the potentially large export itself. No claim of unconditional GRH.
