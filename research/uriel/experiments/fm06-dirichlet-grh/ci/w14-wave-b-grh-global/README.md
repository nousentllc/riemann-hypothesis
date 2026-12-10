# Actual finite, tail, and precise GRH global composition

This study builds a literal four-root Lean join using the accepted full100 finite theorem, the accepted uniform-tail/sharpness objects, and freshly rebuilt copies of the precise LLS adapters. It does not infer acceptance merely from separately accepted implication types.

## Exact resulting premises

The four new roots in `FM06.WaveB.GRHComposition` are:

- `globalSharp`
- `globalSharpEquality`
- `globalStrict`
- `weakUniversalIffCoefficient`

Each retains exactly the analytic arguments `FM06.W09.Global.MiddlePremises` and `Erdos985.DirichletLNonvanishingRightOfHalf`, plus its ordinary modulus/coefficient/domain arguments. The finite input is the actual `FM06.WaveB.finitePremise`; tail arithmetic is supplied by the existing accepted adapter; the precise GRH proposition supplies `LLSOutside` through `llsOutsideOfGRH`.

The single final compilation prints types and transitive axiom lists for all four new roots and the actual finite, tail, and LLS inputs: seven targets. `propext`, `Classical.choice`, and `Quot.sound` are the only allowed axioms. No GRH provider is imported, and the twelve middle exclusions are not proved here. Equality, strictness, and coefficient optimality remain conditional on those exact two propositions. Independent global proof replay remains separate.

## Input acceptance gate

`analytic-input.json` must contain the final successful six-root analytic study's run, attempt, source commit, artifact ID, byte count, SHA-256, and artifact name. The pinned accepted input is run `48534115645`, source `eda88c2b86b05a9ea6a79a5aa2e5e928b45b6bfd`, artifact `16400267409` (48,609,260 bytes), SHA-256 `f2144d0cb56e2f17ac1011303751d6aba5823911b4598360c0da39014bda9cf0`. Its predecessor compiled the sources but failed the readback parser; that earlier attempt is not accepted by this protocol. The helper rejects pending or incomplete pins.

Recovery checks the authenticated run and artifact metadata, full ZIP digest, archive path safety, all manifest entries, complete 149-module build, and exact six-root verdict. The two adapter sources must retain these hashes:

| Source | SHA-256 |
| --- | --- |
| `W09LLSStatementAdapter.lean` | `a6fdcbe8862d11610c0366bf7d189c8a2508912d94aa9c43716bf78fbc836a96` |
| `W09LLSFromGRH.lean` | `993f6171e3f06aa2d4a461aab43e11680c1fe02dbd2b3e2e4c36c1b419e4a3d8` |

The full100 and tail recovery pins are unchanged from the accepted composition protocol: full100 run `48514539474`, source `0fe9efe233b55ebd4b80b565fd34074abd56cda9`; tail run `48526813646`, source `ad7e7a980071f8b43977684e4ad2278b9a289cbf`.

## Shared-object compatibility is checked before expensive recovery

The first analytic archive's `W09Elementary.olean`, `W09CoefficientLower.olean`, and `W09GlobalEnvelope.olean` are byte-identical to the accepted tail/full100 objects. `initial-shared-comparison.json` records those observed comparisons, without treating the failed analytic run as an accepted input.

Standalone historical finite/tail copies of `FM06.PrimeOrder.olean` and `FM06.InverseObstruction.olean` were not available locally. The workflow therefore builds the small pinned FM06 foundation freshly and records its source/object comparisons with the analytic archive. Exact source equality is required. It does not put any archived FM06 or W09 object on the analytic search path.

The accepted analytic graph is used to isolate exactly 140 upstream modules: LLS, Erdos985, Robin, Ankeny, Vendor, and the fixed compatibility shim. Source import lists are checked against that graph. Any FM06/W09 dependency in the isolated upstream closure is rejected. The local isolation check exposed 248 files totaling 136,671,256 bytes, including required object companions; it exposed no archived FM06/W09 objects.

Both W09 LLS adapters are then freshly compiled against the fresh foundation, the exact accepted W09 interface, and this isolated upstream closure. Their three readbacks and allowed axiom inventories must pass before any large producer recovery begins. This supplies actual compatibility evidence even if compiler serialization makes a historical FM06 object differ.

## Efficient heavy phase

After the fresh bridge preflight:

1. Restore the exact G3 common closure and production partition.
2. Recover the accepted 100 producer batches once; compare all batch identities with the accepted full100 receipt.
3. Import the accepted aggregate and finite adapter objects, accepted tail/sharpness objects, and fresh LLS bridge objects in one environment.
4. Compile only `W14WaveBGRHGlobal.lean` as the new heavy composition.
5. Audit the seven readbacks and confirm that the four new types contain the precise middle/nonvanishing arguments and no `FinitePremise`, `TailArithmetic`, or `LLSOutside` parameter.

The study does not rerun the older full-global workflow, the 100-batch import probe, the producer proofs, the aggregate, the finite adapter, or the eight tail roots. Its concurrency group is unique: `fm06-wave-b-grh-global-${{ github.ref }}`.

## Instrumented retry and retained outputs

The unchanged theorem source now runs under the [instrumented retry protocol](RETRY-PROTOCOL.md): verified cgroup boundaries, a twenty-minute compiler budget, five-second resource observations, and early plus intermediate artifact uploads. The original failed run's cause remains undetermined beyond hosted-runner communication loss. The new boundaries are engineering safeguards, not a diagnosis.

The job limit is 90 minutes. MemoryHigh is 12 GiB, MemoryMax 13 GiB, MemorySwapMax 4 GiB, and Lean uses two workers with a 200% CPU quota. The existing 128 GiB sparse compressed Btrfs image, 24 GiB swap backing, and safe cleanup helper remain. GNU time still measures the real compiler from inside the service. All seven individual root audits remain mandatory.

The final artifact preserves the new Lean source/object if produced, fresh bridge sources/objects and receipts, compiler/resource logs, exact accepted-input receipts, the accepted analytic ZIP, source/graph inventories, the resource-control receipts and final checksum manifest. Earlier checkpoint artifacts preserve the compatibility and producer-recovery evidence before the expensive import. Intermediate telemetry artifacts survive independently of a later final upload.

## Controls and current local status

Nineteen join controls and six inherited recovery controls pass in normal and optimized Python. They cover pending/mismatched analytic pins, forbidden shared-module dependencies, altered proof inputs, unwanted declarations, omitted readbacks, extra analytic parameters, and unsuccessful compiler resource records. Workflow YAML and embedded shell blocks are checked separately before staging.

The retry adds eight local resource controls and three small hosted service controls before producer recovery. These controls are not theorem acceptance. Local Lean compilation is not available in this workspace. Only the hosted compilation and exact terminal audit can accept this study.
