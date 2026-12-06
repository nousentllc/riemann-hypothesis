# W03 · Closing chunk 13

Lean 4.36.0 checked nine declarations under exactly `propext`, `Classical.choice` and `Quot.sound`. They include the split proof for every modulus in [2²⁷, 2¹⁰⁰) and a proof of the original field `LLS.Check.checkChunk 1024 4 (2^27) (2^100) = true`. The latter can replace the pinned native proof at its original use site. [Types and axiom lists](Closed13.log) · [Proof assembly](Closed13.lean)

## Split, suffix and original schedule

The first scheduled block starts at 134,217,728 and ends at 142,606,336. Its split at 139,686,483 produces two adjacent half-open intervals. Each passes the original uniform and block tests. Lean also checked that the uniform test fails for the unchanged left endpoint when the right endpoint is either 139,686,484 or 142,606,336. The remaining 834 original blocks form a single proof carrying its endpoints and step count. With the split, the cover has 836 blocks. At the original endpoints the checker has 835. [Route semantics](Route13.lean) · [Row-by-row exact arithmetic](rows.csv)

The finite Cesàro sum is monotone in its cutoff. Two certified rational lower bounds supply the first 214 uniform rows. The other 622 use the pinned logarithmic lower bound. A single anchor at 700 leaves negative margins at cutoffs 705 and 709. Certifying the sum at 705 resolved both. The smallest conservative margin across all split-cover rows is approximately 0.02401656. The generated witnesses each undergo Lean arithmetic checks and a proof relating them to the actual upstream block data. [Monotonicity](CesBound13.lean) · [Soundness bridge](Sound13.lean) · [Failed one-anchor trial](one-anchor-control.json)

For the original first block, the product of the first nine primes exceeds every modulus in the block. The at-most-eight-prime bound gives a divisor cost at most 1,553,665,443,957 against an integer budget of 1,631,281,136,341. This settles the original first step for all 8,388,608 moduli. Appending the certified suffix establishes the original checker Boolean. The failed elaboration of an earlier assembly and its exit status are preserved in the development directory. [Divisor proof](Fallback13.lean) · [Integer budget](divisor-budget.json) · [Development evidence](development)

## Conditional consequences

The local Bach and Miller proofs use certified results for chunks 12, 13 and 14. Each retains exactly the native axioms for chunks 0 through 11 and the three standard axioms. Replacing chunk 13 removes precisely one native axiom relative to the previous local revision and three relative to the pinned source. Their premise is still `Erdos985.DirichletLNonvanishingRightOfHalf`. The separate full GRH-provider build remains open. [Actual theorem types](Consumers13.log) · [Exact axiom difference](axiom-delta.json)

## Export checks

| Export | Bytes | Verified con-ron | Lean export checker |
|---|---:|---|---|
| Nine chunk-13 roots | 270,211,916 | Accepted 45,056 declarations in 106.6 s | Accepted in 154.8 s |
| Conditional Bach and Miller | 629,576,818 | Declined at retained chunk 0, exit 2 in 40.4 s | Accepted in 353.9 s |

Con-ron used three workers on the closed export. The [closed checker log](closed-conron.log) and [conditional checker log](app-conron.log) record the distinct dispositions. The [results manifest](results.json) identifies each export by its SHA-256 digest.

## Reproduce

Use Python 3.11 or later, the pinned Darwin arm64 tools, a built LLS checkout at commit `649ccd812871bba1c41e7a9783ac267d4bdce574`, and the builds from the earlier [chunk-12](../uniform/REPORT.md) and [chunk-14](../dyadic/REPORT.md) editions. Start in the FM-06 experiment directory. The four environment variables below identify those existing directories. Each output path must be fresh. No API key or model request is used.

```sh
python3 records/chunk13/replay.py --bin "$FM06_BIN" --lls "$FM06_LLS_CHECKOUT" \
  --records records --prior12 "$FM06_CHUNK12_BUILD" --prior14 "$FM06_CHUNK14_BUILD" \
  --work /tmp/fm06-chunk13-source

```

The source runner checks the recorded toolchain and pinned source bytes, traces prior local proof imports, regenerates all 836 witness rows, compares 838 upstream observations, and compiles and exports the nine roots and two conditional applications. Use `--regenerate-only` for the witness and source comparison. [Preflight](preflight.json) · [Prior proof inputs](prior-inputs.json) · [Regeneration hashes](regeneration.json)

The [run inventory](run-inventory.csv) gives commands, wall and CPU time, peak memory and log hashes. The [module inventory](proof-sizes.csv) gives proof-source and compiled sizes. CPU includes the Lean path lookup. Timings were taken on a shared local host. The individual exports group multiple roots and include their transitive dependencies. [Full technical report](../../reports/Legacy%20Reports/FM06-Bridging-the-Finite-Range.pdf) · [Dependency and license audit](../baseline/evidence/dependency-license-manifest.json)
