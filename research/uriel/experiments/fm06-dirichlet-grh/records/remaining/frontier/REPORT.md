# The First Sixteen Frontier Tests

FM-06 W03 · Continuation checkpoint · 1 December 2026

Both export checkers accepted **16 exact local reachability statements** using the three standard Lean axioms. The proofs cover all saved stages with prime-power modulus at least 529 in chunks 1–3. Chunk 1 contributes five tests, chunk 2 eight, and chunk 3 three. The original whole-field proofs for chunks 1–3 remain open. This run targets those three chunks.

Fourteen stages have a primitive residue in the original seed list. Chunk 3's stage at 729 and chunk 2's stage at 1369 use short products of available residues. At 729, the product of 13 and 17 gives 221, whose powers at the prime divisors of 486 yield 728 and 487. At 1369, the product of 1261 and 732 reduces to 346. The corresponding powers for group order 1332 are 1368, 787 and 223. In each case the proved statement keeps the original seed list. The product lemma uses the existing closure characterization and multiplication by the available factors to justify the additional generator.

Both checkers accepted the same 36,629,908-byte stream. Verified con-ron accepted 9,108 declarations. [Export roots, commands, timings and SHA-256](remaining-frontier-result.json) · [Numerical selection](frontier-selection.json) · [Product proof](OrderProduct.lean)

## Reproduce from a fresh copy of this directory

Use the absolute-path variables in the [lower-schedule reproduction guide](../../lower/REPORT.md) for the pinned toolchain and prior builds. The order module directory is the completed chunk-4 order replay containing both `OrderPrimitive.olean` and `OrderWitness.olean`. Set `FM06_LIGHT_BUILD` to that directory and `FM06_LOWER_BUILD` to the prior certified lower build. The driver accepts `FM06_LEAN_BIN`, `FM06_LLS_CHECKOUT` and the earlier `FM06_CHUNK11_BUILD` through `FM06_CHUNK14_BUILD` paths.

```sh
python3 select_frontier.py "$FM06_SEED_RECORD"
python3 render_order_stages.py frontier-seeds.json RemainingFrontier.lean --minimum 529
python3 check.py RemainingFrontier 1800 lean -o RemainingFrontier.olean RemainingFrontier.lean
python3 check.py OrderProduct 1800 lean -o OrderProduct.olean OrderProduct.lean
python3 verify_frontier.py
```

`FM06_SEED_RECORD` points to the directory containing `seeds1.json`, `seeds2.json` and `seeds3.json`, recorded in [input pins](input-pins.json). The initial unsuccessful product example elaboration is preserved under `development/`. The reusable product lemma and both exact examples compile and print the expected axioms in the accepted attempt.

## Next open obligation

Integrate the proved local results into the original chunk-3 fallback certificates, complete the other local stages, then verify the exact 711-row schedule and both field export verdicts. The index-two route for even prime powers has a verified generic subgroup lemma and still needs its executable integration for these fields.
