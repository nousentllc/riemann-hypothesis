# FM-06 W03 · analytic divisor-budget certificates

**30 November 2026.** Targets are the original `LLS.Check.blockOK` proposition and its quantified `LLS.Good2` consequence for each of two intervals from the published chunk-zero schedule. The source is LLS commit `649ccd812871bba1c41e7a9783ac267d4bdce574`, with log precision 1024 and width exponent 10. All work used the local pinned toolchain. API requests and external compute charges were both zero.

## Exact arithmetic

| Upstream block | Cutoff x | Modulus q | Contributing primes ≤ x | Scaled divisor cost | Integer budget | Margin |
|---|---:|---:|---|---:|---:|---:|
| [287,288) | 64 | 287 | 7, 41 | 85,060,280,937 | 231,672,942,818 | 146,612,661,881 |
| [2048,2050) | 116 | 2048 | 2 | 230,533,052,288 | 379,750,314,557 | 149,217,262,269 |
| [2048,2050) | 116 | 2049 | 3 | 146,633,308,328 | 379,750,314,557 | 233,117,006,229 |

The scale is 2³². Upstream counts each qualifying prime divisor once. The other prime factor of 2049 is 683, above the cutoff of 116. Each strict cost comparison is checked under its own block’s rational budget and cutoff. A single universally quantified theorem covers both 2048 and 2049. In the chunk-zero recurrence, the two selected blocks have zero-based indices 284 and 2045. Width remains one through start 2047, making [2048,2050) the first width-two block. The original uniform-budget test evaluated to false on both intervals. The certificates establish the successful per-modulus branch directly.

## How the certificate works

1. The local observer evaluates the pinned public code to propose rational data, a prime list, integer weights and a budget. The Python renderer writes those values as candidate Lean literals.
2. The reusable Lean proof in `BoundedTable.lean` shows that the prime search in the Cesàro sum can be restricted to primes at most the cutoff. For positive n, a prime exceeding the cutoff also exceeds n and cannot divide it. The proof handles n = 0 separately. A second lemma moves the prime cutoff ahead of trial division on the unused suffix of the 2,000-entry range.
3. Each block supplies exact, kernel-checked equalities for the cutoff, the Cesàro sum, all fields of the upstream block record, the filtered prime list, admissibility of its weights, the weight list, and the floor of its scaled budget. There are 18 tabulated primes at cutoff 64 and 30 at cutoff 116. The final lemma proves the divisor comparison for every modulus in the block. Its proof selects the divisor-budget disjunct explicitly, so success does not depend on generator fallback.
4. The interval module applies the original `blockOK_sound` to the proved Boolean. The exported roots are the Boolean theorem, the interval theorem, the budget, and the divisor cost(s). The axiom readbacks in the interval logs cover the Boolean, the exact divisor costs and the interval theorem. Each export is checked as a separate file.

The direct one-line `decide_cbv` attempt on 287 exceeded the default simplification step limit. Its failing source and receipt are included. Lean’s recovery diagnostic in that failing log has no role in either accepted proof. The earlier [8,9) pilot used a generator witness. The new examples exercise the analytic per-modulus branch. They do not discharge a complete chunk. The full-range baseline retains all 15 native-computation axioms. A useful subsequent target is a scheduled block certified by the uniform branch, followed by assembly of an entire chunk with its mixed branch types accounted for.

## Replay

Regenerate the proof export from source with the pinned Lean 4.36.0 tools. See the [reproduction guide](../../reproduction/README.md).

To rebuild from source, set `FM06_LEAN_BIN` to the pinned toolchain's binary directory and `FM06_LLS_CHECKOUT` to the previously built, pinned LLS checkout. The script defaults to the prior FM-06 private workspace.

```sh
sh replay.sh 287 2048
python3 schedule.py 287 2048
```

To audit witness discovery, inspect the two observer sources and their logs, then run `python3 make_block.py 287` or `python3 make_block.py 2048` in a scratch copy. The renderer reads the corresponding observer log. Lean re-establishes the resulting obligations against the pinned definitions. The export sizes include the transitive dependencies of the soundness theorem. Wall and CPU times are single-run measurements. The two checkers ran concurrently on the local machine, and the 287 run overlapped a diagnostic replay of the arithmetic declarations. CPU receipts include the child process used to resolve the Lean search path.

[Upstream checker](https://github.com/senamakel/lls-grh/blob/649ccd812871bba1c41e7a9783ac267d4bdce574/LLSCheck.lean) · [Upstream soundness](https://github.com/senamakel/lls-grh/blob/649ccd812871bba1c41e7a9783ac267d4bdce574/LLS/Bach2/Sound.lean)

## Measured verification results

Both proof exports passed verified con-ron and Lean’s export checker. The Boolean, divisor costs and interval statements each printed exactly `propext`, `Classical.choice`, and `Quot.sound`.

| Block | Block proof, wall s | Interval bridge, wall s | Export bytes | Declarations | con-ron, wall s | Lean checker, wall s |
|---|---:|---:|---:|---:|---:|---:|
| [287,288) | 7.04 | 52.17 | 265,623,149 | 42,298 | 179.78 | 62.92 |
| [2048,2050) | 27.46 | 52.53 | 265,633,047 | 42,298 | 1080.65 | 235.83 |
