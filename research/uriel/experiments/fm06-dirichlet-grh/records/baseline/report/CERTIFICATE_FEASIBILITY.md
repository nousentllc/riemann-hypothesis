# W03: certificate replay feasibility

## Scope and design

These are engineering pilots, not an ARCF comparison. The source checker modules `AnkenyCheck.lean` and `LLSCheck.lean` were copied unchanged into a core-only Lean 4.36.0 project. Their byte identities are recorded in `evidence/pilot-source-copies.json`. This removes Mathlib loading from the computational pilot but does not replace the full analytic soundness proof. Every reported final-theorem axiom reduction remains zero unless the entire final theorem is rebuilt and its closure checked.

Two strategies were compared for the same Boolean propositions: native computation and direct kernel reduction via `decide +kernel`. Separate generation certificates were then supplied for unit groups modulo 3, 5 and 6. These use the existing `reachesAll` checker with explicit generators [2], [2], [5], rather than asking the kernel to reproduce the complete search. The corresponding subgroup-generation theorems use the existing `closure_eq_top_of_reachesAll` soundness lemma.

## Observations

| Target | Native route | Kernel route | Interpretation |
|---|---|---|---|
| `checkChunk 1024 0 5 7 = true` | Accepted; standard three axioms plus one native axiom | 60-second timeout | Direct reduction is not yet a feasible replacement under this pilot budget |
| Exact upstream chunk 14 | Accepted in 18.18 wall seconds / 7.49 measured core seconds; one native axiom | 60-second timeout | A valid native result does not establish a feasible kernel replay of the same computation |
| `reachesAll` q=3,5,6 with supplied generators | Not needed | Accepted; zero axioms for the three Boolean certificates | Concrete certificate checking avoids the generation search on these tiny instances |
| Three group-generation consequences | Not needed | Accepted; `propext`, `Classical.choice`, `Quot.sound` only | Existing soundness bridge composes with the certificates; no new custom axiom |

The three Boolean proofs were exported as 404 declarations and accepted both by `con-ron --verified --jobs=1` and by `leanchecker --from-export`. See exact commands, timings and checker output in `logs/certificate-*`. The subgroup-generation bridge compiled separately with its three-axiom closure in `logs/generator-bridge.log`; the tiny Boolean export does not include that Mathlib bridge.

## Negative controls and limits

An initial proposal `checkChunk 1024 10 3 4 = true` evaluates to false. Inspection found that the checker consumes its `hi-lo` fuel while processing the one block and then reaches its zero-fuel branch before the terminal-range test. This is a conservative completeness limitation of that particular call: it rejects the candidate; it does not certify a false mathematical statement. The upstream chunks have larger ranges and are not this call. Preserve `PilotNative03.lean`, `PilotKernel03.lean`, probe output and failed receipts. A false pilot must not be removed from the evidence trail or reported as an upstream counterexample.

Native proofs move the Boolean truth assertion across a trusted native-computation boundary. They are not automatically defects. The desired certificate design separates an untrusted generator from a kernel-checked verifier, with explicit witnesses for group generation and rational budget inequalities. Tiny certificate replay demonstrates the mechanism, not full-scale feasibility.

The 15 source chunks cover 16,927 relative-width blocks. A block may certify a whole interval analytically, or invoke more granular generation checks. Thus 16,927 is neither a count of all modular computations nor the number of required witness records. A useful next implementation instruments the existing Boolean checker to emit a typed decision trace, proves the replay relation, and measures trace size before attempting every chunk. Full replacement requires each block's exact arithmetic/budget premise, interval adjacency, small-modulus handling and analytic-tail join. No direct extrapolation from three tiny certificates to moduli below 2^2500 is justified.

Runs overlapped with build work. Wall/core values are engineering observations, not matched-compute performance estimates. Timeouts provide no rejection of the mathematical proposition and incomplete descendant CPU accounting is labeled in the metrics. No full finite-range axiom was removed in this session.

## Full certificate interface

`CertificateInterface.lean` parameterizes the exact 15 upstream checker propositions, retains their original boundaries, and composes `checkChunk_sound`, the finite-range split and the analytic tail. Its Bach and Miller consequences compiled with only the three standard axioms. This differs from the baseline theorem by an explicit `FiniteCertificates` hypothesis. It provides a target for future verified certificate producers; it does not fill that hypothesis or reduce the baseline's actual native axiom count. The upstream-derived interval proof retains its GPL-3.0 notice and license text. See `BUILD_CLOSURE.md` for export/checker results and the separate native baseline decline.
