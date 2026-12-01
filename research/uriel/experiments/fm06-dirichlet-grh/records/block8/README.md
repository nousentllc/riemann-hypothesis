# FM-06 W03 · one public finite-range block

**2026-11-30.** Lean 4.36.0 accepted the complete upstream Boolean check for the interval from 8 inclusive to 9 exclusive. The exported proof and its group-theoretic consequences passed verified con-ron and Lean's export checker.

## What the model supplied

The request used public inputs from LLS commit `649ccd812871bba1c41e7a9783ac267d4bdce574`. The model proposed the generators 3 and 5. Their product is 7 modulo 8, so together with 1 they reach every unit modulo 8. Lean accepted the model's `rfl` proof of `Ankeny.Checker.reachesAll 8 [3,5] = true` with zero axioms. Lean rejected its proposed `rfl` for the full upstream block. The negative compilation receipt includes Lean's recovery diagnostic and is excluded from the export. The model also suggested simplifying checker definitions as a fallback. The accepted full proof is a local construction.

## What the full proof establishes

| Accepted declaration | Meaning | Printed axiom closure |
|---|---|---|
| `api_generators8` | Explicit two-generator Boolean witness | Empty |
| `W03Block8.generated_by_api_witness` | The small units at cutoff 8 generate the full unit group modulo 8, using the model's witness | `propext`, `Classical.choice`, `Quot.sound` |
| `W03Block8.block8` | `LLS.Check.blockOK 1024 8 9 = true` | Same three |
| `W03Block8.interval_sound` | For every natural q with 8 ≤ q < 9, the upstream predicate `LLS.Good2 q` holds | Same three |

Chunk zero starts at 3 with width exponent 10. The pinned recursion advances by the larger of 1 and floor(a/1024), clipped at the chunk endpoint. It visits 3, 4, 5, 6, 7 and 8 in order, giving the actual block [8,9). The model and proof obtain the rational log lower bound 20794415409/10000000000. The floor of twice its square is 8. In the low-cutoff branch the upstream checker searches its own list and selects [3,5,7]. The local proof establishes that list by eliminating candidates at least 8 before computing the remaining prefix. This preserves the upstream Boolean computation and makes the two generator lists' roles explicit. The pinned soundness theorem then supplies the interval statement.

The full proof compiled in 39.83 wall seconds (11.19 process CPU seconds including environment lookup). The shared 265,501,630-byte dependency export contains 42,297 declarations. Verified con-ron accepted it in 38.98 wall seconds and the Lean export checker accepted it in 33.65 seconds. These are single-run timings. The export size includes transitive library declarations. One singleton block is certified. All 15 native-computation axioms remain in the earlier full-range theorem. The low-cutoff branch tested here gives no timing evidence for the analytic budget blocks.

## Reproduce the verification

Regenerate the proof export from source with the pinned Lean 4.36.0 tools. See the [reproduction guide](../../reproduction/README.md).

For source elaboration, use the pinned built LLS checkout, the pinned Ankeny source and the toolchain recorded in `source-pins.json`. The script locates the original workspace by default. For another installation set `FM06_LEAN_BIN` to the Lean 4.36.0 binary directory and `FM06_LLS_CHECKOUT` to the built LLS checkout. New receipt names preserve all archived results.

```sh
python3 check.py witness-replay 120 lean -o ApiGenerators.olean ApiGenerators.lean
python3 check.py block-replay 180 lean -o VerifiedBlock.olean VerifiedBlock.lean
python3 check.py proof-replay 600 leanexport VerifiedBlock -- W03Block8.block8 W03Block8.interval_sound W03Block8.generated_by_api_witness
python3 check.py independent-replay 600 con-ron --verified --jobs=1 proof-replay.log
python3 check.py kernel-replay 600 leanchecker --from-export proof-replay.log
```

The prompt, Lean source and checker receipts accompany the study. The source replay runs without model access.

[Public pinned checker](https://github.com/senamakel/lls-grh/blob/649ccd812871bba1c41e7a9783ac267d4bdce574/LLSCheck.lean) · [Block soundness](https://github.com/senamakel/lls-grh/blob/649ccd812871bba1c41e7a9783ac267d4bdce574/LLS/Bach2/Sound.lean)
