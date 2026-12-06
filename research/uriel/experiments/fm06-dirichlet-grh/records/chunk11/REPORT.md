# Two Exceptional Moduli

## Formal result

The original checker field is `LLS.Check.checkChunk 1024 10 (2^25) (2^26) = true`. The 711 contiguous scheduled blocks cover all 33,554,432 moduli in the half-open range. The certificate uses the pinned upstream checker and its soundness theorem to establish `LLS.Good2 q` throughout the range. The count of 711 is axiom-free. The original field, its quantified consequence and the other five roots of this export each use exactly the three standard axioms. [Exact types and axiom lists](Closed11.log) · [Original schedule assembly](Closed11.lean)

Rows 49 and 148, indexed from zero, contain the only moduli reaching or exceeding their actual divisor budgets. For 35,225,190 at cutoff 603 the excess is 9,649,421,530 scale units. For 38,798,760 at cutoff 610 it is 9,356,062,951. Both the uniform failure and the exact integer comparisons are checked in Lean. Both generation proofs use the original complete candidate list. [Controls](Controls11.lean) · [Generation proofs](Fallback11.lean) · [Exact integer data](exceptions.json)

## How the proof works

1. Exact rational calculations reconstruct each original cutoff, endpoint logarithm and budget. The eight-charge cap passes on 437 rows individually. Using the worst endpoint separately in each of 50 cutoff families closes 425 rows immediately.
2. On the other 286 pooled rows, omission of an individual prime gives a stronger bound. Any surviving high-cost modulus must be a multiple of the product of the first six, seven or eight primes, as specified by its family. Only 132 such multiples occur in the family intervals. Lean checks their costs, allowing the two identified generation fallbacks. [Divisibility lemmas](SieveBridge.lean) · [Cutoff families](families.json)
3. For any modulus greater than one and any list of multipliers, the upstream work-list search returns true exactly when every predicate containing 1 and closed under the multipliers contains all unit residues. The proof tracks marks, pending vertices, processed cardinality and fuel. A modular lifting certificate reaches every unit through the eight pairwise coprime prime powers of each exceptional modulus. Lean verifies the smooth products from actual permitted generators. [Search characterization](SearchCharacterization.lean) · [Fuel and mark invariant](BFSComplete.lean) · [Lifting theorem](UnitLift.lean) · [Witness words](lifts.json)
4. A separate exhaustive sieve consumed the prime weights and row budgets from the pinned Lean executable and checked every modulus. The first maximizer and exact maximum per row are retained. [Executable readback](observe.log) · [Sieve results](exhaustive.json) · [Row maxima](row-maxima.csv)

## Conditional consequences

The local Bach and Miller theorems retain their original Dirichlet nonvanishing premise. Against the preceding local revision only the native computation for field 11 disappears. The current transitive axiom sets consist of the standard three and native fields 0 through 10. [Printed theorem types and axiom lists](Consumers11.log) · [Exact set differences](axiom-delta.json)

## Replay

Start in the FM-06 experiment directory. Use Python 3.11 or later and supply the recorded Lean 4.36.0 Darwin arm64 binary directory, the built pinned LLS checkout and the three previous local build directories. The [toolchain and source preflight](preflight.json) and [prior import manifest](prior-inputs.json) record their identities. Previous editions provide [chunk-12](../uniform/REPORT.md), [chunk-14](../dyadic/REPORT.md) and [chunk-13](../chunk13/REPORT.md) source replay instructions. Each output directory must be new.

```sh
python3 records/chunk11/replay.py --bin "$FM06_BIN" --lls "$FM06_LLS_CHECKOUT" \
  --records records --prior12 "$FM06_CHUNK12_BUILD" --prior13 "$FM06_CHUNK13_BUILD" \
  --prior14 "$FM06_CHUNK14_BUILD" --work /tmp/fm06-c11-source --workers 2
```

The source runner regenerates the rational-sum proofs, cutoff families, modular words, schedule and controls. It checks their bytes, queries the upstream executable and runs the independent sieve before compiling and exporting. The `--regenerate-only` option stops after these comparisons. [Regenerated file digests](regeneration.json)

The [export matrix](../../reproduction/export-matrix.csv) records the four historical checker targets and hashes.


[Exact checker results](results.json) · [Commands, resource measurements and logs](run-inventory.csv) · [Proof sources and compiled sizes](proof-sizes.csv) · [Named technical report](../../reports/Legacy%20Reports/FM06-Two-Exceptional-Moduli.pdf)

## Transfer to chunk 10

A separate exhaustive survey covered 16,777,216 moduli in chunk 10 and identified 22 individual divisor-budget exceptions. Lean certified all 22 generation fallbacks using the same lifting theorem. Their separately registered export is `chunk10-fallbacks`. A proof that these sites exhaust the necessary fallbacks across the original schedule and an assembly of the full chunk-10 Boolean remain open. [Survey and witness inputs](chunk10-frontier.json) · [Lean proofs and axiom lists](NextLifts.log)

A numerical test of the next divisibility proof found a smaller set to check. Branching on whether each prime divides the modulus and pruning sums below the shared cutoff budget left **164 candidate moduli** across 48 cutoff groups when the enumeration threshold was one multiple. Of these, 24 reach the pooled budget and 22 reach their own row budget. The remaining two need their stronger row-specific budgets. All five tested thresholds recovered the same 22 exceptions as the full sieve. The branch-tree exclusion steps still require a Lean proof. [Search results](chunk10-screen.json) · [Reproduction script](chunk10_screen.py)

From the experiment directory the following command reproduces this numerical test.

```sh
python3 records/chunk11/chunk10_screen.py records/chunk11/observe10.log \
  records/chunk11/chunk10-frontier.json /tmp/fm06-chunk10-screen.json
cmp /tmp/fm06-chunk10-screen.json records/chunk11/chunk10-screen.json
```
