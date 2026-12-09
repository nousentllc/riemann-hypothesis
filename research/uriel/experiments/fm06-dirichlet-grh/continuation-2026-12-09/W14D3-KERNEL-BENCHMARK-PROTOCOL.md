# W14D.3 controlled kernel benchmark protocol (candidate; not executed)

## Scope and gate

Freeze this protocol before benchmarking. Use the accepted W14D.2 raw reference, pinned 9424678bb699c8aca2f156e9bec4880cdc001a38, and the optimized executable block implementation only after its exact source, proof and smoke/control gates pass. The accepted arithmetic refinement is 2187394ae1ef18ba5aad39c95bbec304f5b62408, run 48356987948. Candidate integrated block source ced28c76c67851ef52aee7ee22a5294bd9c37359. Record the final accepted source and toolchain/manifest identity rather than silently using latest branch HEAD.

Previously frozen routing-only domains 3..64, 3..512, 3..20,000 at y=13 and 139 remain. Use the same endpoints for the integrated measurements. Pilot workload 3..63 is a correctness gate, not a performance result. A large block that times out or is rejected remains in the table; do not shrink its scope and call it a success.

## Three distinct comparisons

A. **Identical arithmetic work.** Freeze a common list of (m,l,y) and full or deliberately corrupted rank witnesses. Generate a shared Lean data module once per block. The reference rawFullCheck and optimized fullFast check exactly the same pairs and the same expected bits; compare kernel proof compilation costs only after data module compilation. Verify their bitwise equality through the accepted theorem and independently require the expected bit on each pair. No native_decide. If a naturally deficient pair has no inverse witness, preserve the deficiency and use a rejection test; absence of a full witness is not proof of actual deficiency. Obtain an independent annihilator witness for genuine deficiency classifications.

B. **Routing savings.** Compare the conservative W14D.2 relevant-order route with the exact W14D.1 minimal-cost candidate route interpreted by the fast checker. Separate counts of input moduli, shape-pruned moduli, candidate-order pairs, retained pair checks, reference-only pairs, table requests and distinct validated factorizations. Compare observed costs with identical arithmetic where possible; do not attribute routing workload differences to modular exponentiation. A successful block proves exclusion only on its stated coverage; explicit coverage obligations cannot be replaced with counts.

C. **Integrated blocks.** For positive intervals check each fixed shard and compose exact interval coverage. Use offset loops and sharding at a frozen width (64 initially, 512 for scale). For a naturally rejected block at cutoff 13 or 139, preserve its outcome, identify rejected pairs with verified witnesses where available, and do not assert the exclusion theorem. The expected bit is not an input to the mathematical soundness theorem.

## Resource measurements

- Same runner image, pinned Lean 4.35.0, same dependency manifest, single-job evaluation, fixed resource limit and identical shared data. Compile data once; record data generation CPU/wall time, data compilation, source bytes and compiled module bytes separately from checker proof build.
- Three paired runs, interleaved AB/BA/AB (or explicitly balanced order over blocks). Record raw per-run wall seconds, user/system CPU, peak RSS, exit code, generated proof module size, and exact command. Report medians and range, not a statistically significant speedup claim from three repetitions.
- Use /usr/bin/time -v. Proof export bytes require an actual leanexport; do not label .olean size as export size. For a selected identical small block, report separate serialized proof export byte size and stock/independent replay cost where available. Archive manifest and SHA-256 of data, both programs, witness inventory, raw time logs and proof artifacts.
- Explicitly distinguish retained factorization data from repeatedly validating it. Cache hits in the earlier integer routing pilot do not establish time savings.
- Large prime factors or exponent inputs outside the bounded safe domain: include the existing W14C targeted stress samples in a distinct stress suite. Verify every consulted table's prime support and product; do not substitute probable-prime results for proofs. The square-root trial-division reference is not suitable for all 100B-scale prime factors without measurement or certified primality refinement.
- Before any full-scale sweep estimate costs only from measured workload classes, not linear extrapolation from small intervals. Stop for memory/timeout and record an incomplete result; do not mark a failed or skipped shard accepted.

## Acceptance

Require all applicable actual kernel verdicts and no unapproved axioms, matching acceptance bits on the common workload, rejection of missing/incorrect factors, omitted order witnesses and corrupted arithmetic, and exact block interval coverage. Preserve failures. No theorem of 100-billion record envelope, no quadratic closure, no GRH claim. This protocol supplements, not replaces, the earlier routing preflight. Incorporate measured results and limitations in the consolidated W14 technical report, including TeX/PDF and reproducibility ZIP only after acceptance.
