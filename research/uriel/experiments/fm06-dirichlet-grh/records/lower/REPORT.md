# One Sieve, Many Schedules

FM-06 W03 · Technical report · 1 December 2026

Lean certified the complete original checker fields for chunks **5, 6, 7, 8, 9, 10** using exactly `propext`, `Classical.choice`, and `Quot.sound`. These fields contain **2,844 original blocks**. Both export checkers accepted their exact declarations.

Bach and Miller each retained **5 native-computation axioms**, down from eleven at the previous checkpoint. Each still takes the original Dirichlet nonvanishing premise. [Exact types and axiom sets](LowerConsumers.log) · [Axiom delta](axiom-delta.json)

The joined theorem `LLS.Good2 q` covers every modulus in `[2097152, 2^2500)` under the same three axioms. The joined theorem for the extended range was checked by Lean. The independent extension export selects the exact original fields and their soundness consequences. [Joined and original statements](LowerExtended.log)

## Original schedules and the independent sieve

| Chunk | Original blocks | Moduli | Shortlist | Pooled-budget exceptions | Actual row exceptions | Whole schedule |
|---:|---:|---:|---:|---:|---:|---|
| 10 | 711 | 16,777,216 | 164 | 24 | 22 | Lean and both export checkers |
| 9 | 711 | 8,388,608 | 502 | 19 | 19 | Lean and both export checkers |
| 8 | 295 | 2,097,152 | 608 | 36 | 34 | Lean and both export checkers |
| 7 | 416 | 2,097,152 | 1,082 | 104 | 97 | Lean and both export checkers |
| 6 | 295 | 1,048,576 | 854 | 111 | 107 | Lean and both export checkers |
| 5 | 416 | 1,048,576 | 1,430 | 129 | 125 | Lean and both export checkers |
| 4 | 711 | 1,048,576 | 3,578 | 291 | 278 | Open |
| 3 | 711 | 524,288 | 3,979 | 673 | 658 | Open |
| 2 | 712 | 262,144 | 3,963 | 647 | 637 | Open |
| 1 | 713 | 131,072 | 3,829 | 670 | 650 | Open |

The numerical cross-check visited all **33,423,360 moduli** in chunks 1–10. It added the pinned weight of each prime at its multiples, then compared the result against each original row budget. The separate candidate tree identified the same pooled and row exceptions. The table gives distinct candidate moduli within each cutoff group.

## Exact proof exports

| Export | Root count | Byte count | Lean seconds | Verified con-ron seconds | Verified con-ron result |
|---|---:|---:|---:|---:|---|
| [chunk8](chunk8-result.json) | 4 | 273,963,543 | 176.32 | 148.35 | Accepted 46,549 declarations |
| [lower-campaign](lower-campaign-result.json) | 13 | 362,758,243 | 2068.26 | 2135.22 | Accepted 99,080 declarations |
| [extended-campaign](extended-campaign-result.json) | 12 | 295,106,724 | 1675.18 | 1533.57 | Accepted 62,535 declarations |
| [conditional-lower](conditional-lower-result.json) | 2 | 728,253,772 | 2355.33 | 93.75 | Declined at the retained chunk-0 native axiom |

Lean accepted each listed export. The conditional receipt records the exact retained axiom reported by verified con-ron. Wall and CPU times reflect local overlap, memory pressure and the attempt schedule. [Complete timed commands and log hashes](run-inventory.csv) · [Source and compiled proof sizes](proof-sizes.csv)

## Method and resource changes

The case proof bounds a selected sum by a charged prefix and a capped suffix. It discharges a branch when this bound meets the budget, and otherwise refines the divisor or lists its possible multiples. The numerical checker repeats this computation under the kernel. The Lean bridge transfers from the literal weights and retained exception checks to the exact original `blockOK` proposition.

The first packed proof combined the arithmetic with the larger mathematical library. Overlapping cold proof builds saturated local memory. The split separates the core arithmetic from one larger proof assembly. The original chunk-8 first batch checked both parts together and peaked at 4,871,340,032 bytes RSS. Its split arithmetic compilation peaked at 872,235,008 bytes RSS. Those two receipts measure different scopes. This comparison does not estimate the memory of the complete split proof from its arithmetic alone.

At a CRT step, the new proof uses the unit inverse to identify a single target residue. For smaller moduli a few seed words generate that projection through the pinned local search. For chunk 7 the seed data uses 1,021 words across 728 stages. A list with one word per unit would have 9,679 entries across those stages. The separate work-list traversal checked every seed stage in chunks 1–7.

The proof generator reproduced 34 original rendered files byte for byte. The source replay accepts the preserved split modules as inputs and rebuilds their Lean proof terms and exports. The split’s early attempts are preserved with the failed repeated-case proof and the rational zero conversion issue.

Chunks 1–4 have independently matched integer surveys and modular seed traversal. Chunk 4 has 291 pooled exceptions across 711 original blocks and 1,801 seed stages. It has the smallest remaining seed workload among these four chunks. This historical checkpoint preceded the separately replayed [chunk 4 certificate](../chunk4/REPORT.md). [Chunk 4 exhaustive survey](exhaustive4.json)

[Detailed lemmas and construction](METHOD.md) · [Source and binary pins](preflight-lower.json) · [Regeneration hashes](regenerated-lower.json) · [Seed traversal results](seed-crosscheck.json)

## Reproduction from the experiment directory

Set the variables below to absolute paths. The four prior builds are the already-replayed chunk 11, 12, 13 and 14 source directories. The script verifies source and executable hashes and creates a fresh working directory. Its default runs the shared schedule proof and the conditional proof. It can also repeat the earlier individual chunk-8 proof with `--individual8`.

```sh
python3 records/lower/replay_lower.py --bin "$FM06_BIN" --lls "$FM06_LLS_CHECKOUT" \
  --prior11 "$FM06_CHUNK11_BUILD" --prior12 "$FM06_CHUNK12_BUILD" \
  --prior13 "$FM06_CHUNK13_BUILD" --prior14 "$FM06_CHUNK14_BUILD" \
  --work /tmp/fm06-replay-lower --workers 2
```

The source drivers generate and check the corresponding exports. The [public replay guide](../../reproduction/README.md) gives the hash-verifying command for saved streams.

The integer surveys run within a copy of this evidence directory. The first command rechecks all row inputs and re-renders the tree candidates from the pinned executable observations. The next checks the same exception sets independently. The final command verifies the modular seed data by a separate traversal.

```sh
python3 scan.py "$FM06_CHUNK12_BUILD" 10 9 8 7 6 5 4 3 2 1
python3 exhaustive.py 10 9 8 7 6 5 4 3 2 1
python3 check_seed_data.py "$FM06_CHUNK12_BUILD" 7 6 5 4 3 2 1
```

Recreate the original packed Lean inputs and compare them with the observed byte hashes in a separate work directory.

```sh
python3 records/lower/regenerate.py --uniform "$FM06_CHUNK12_BUILD" --pilot "$FM06_CHUNK11_BUILD/chunk10-frontier.json" --work /tmp/fm06-lower-regenerated
```

## Chunk 0 fuel control

The pinned executable confirmed 284 singleton rows below cutoff 64, acceptance with fuel 285, and the two negative controls at fuel 284 and on the clipped checker. [Executable source](ObserveClaude.lean) · [Readback](ObserveClaude.log)
