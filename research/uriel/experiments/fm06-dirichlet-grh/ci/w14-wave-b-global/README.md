# Actual full100 finite and uniform-tail composition

## Objective

Compile `W14WaveBGlobal.lean` with the actual accepted finite proof object and
the accepted uniform-tail/sharpness proof objects in one environment. Four
roots in `FM06.WaveB.FullComposition` retain exactly `MiddlePremises` and
`LLSOutside`: `globalSharp`, `globalSharpEquality`, `globalStrict`, and
`weakUniversalIffCoefficient`. The same process checks and prints axioms for
the actual `FM06.WaveB.finitePremise` and `TailAdapter.tailArithmetic` inputs.

The equality result concerns the witness in the existing interface, with
equality iff the modulus is three. Strictness is for moduli greater than three.
The coefficient result is `WeakUniversal c ↔ sharpConstant ≤ c`.

This path-triggered study protocol (also available by manual dispatch) is not a new compiler verdict. Acceptance needs
the final `.olean`, exit-zero resource record, six type/axiom outputs, and
passing audit. Independent replay is separate; GRH is not formalized here.

## Exact inputs and compatibility

Full100 run `48514539474`, attempt 1, source
`0fe9efe233b55ebd4b80b565fd34074abd56cda9` passed its scientific step and later
failed during unmount cleanup. Its preserved ZIP is 744,955 bytes with SHA-256
`4f41f9d9f578a0ac9b637038d94e5e6365d89c13bad27ae3a06c0893cb7bf9ad`.
It contains the actual aggregate and finite adapter objects; the producer
import closure remains in the 100 original production archives.

Tail run `48526813646`, attempt 1, source
`ad7e7a980071f8b43977684e4ad2278b9a289cbf`, artifact `16397505967` passed all
eight roots. Its ZIP is 3,407,047 bytes with SHA-256
`af564ae72fc883f49b3e7198c19a81069a30198d19c22e12af66e703954f70e7`.

Local exact-byte inspection established that both studies' shared
`W09CoefficientLower.olean` and `W09GlobalEnvelope.olean` are identical.
The tail `W09Elementary.olean` equals the accepted G3 object. Recovery checks
these identities again, together with the Lean version and lake manifest.

G3 run `48490324438`, artifact `16376155932`, supplies the finite-band objects
and twelve common packed producer objects through its existing pinned recovery
protocol. Their hashes are compared with the accepted full100 receipt.

## Efficient execution

1. Verify and restore both accepted result ZIPs, including exact digests,
   manifests, theorem inventories, and object hashes.
2. Prepare Lean 4.35.0, mathlib
   `56a005855ea17e0b0958f73ec801ae140b0a1679`, and the repaired FM06 foundation.
   Recover G3 and compare shared environment identities.
3. Regenerate the pinned partition CSV. Use the accepted production
   `recover.py` to verify every original archive manifest and extract all
   2,100 objects. Compare all batch identities with the full100 receipt.
4. Compile only `W14WaveBGlobal.lean`, the sole new process loading the complete
   producer closure. Audit its six printed/typechecked roots.
5. Preserve exact input receipts and run bounded cleanup. Cleanup failure
   retains its own status and backing resources.

There is no recompilation of producers, common packed dependencies, import
probe, aggregate, finite adapter, or accepted tail roots. No opaque replacement
is substituted for recovered proof objects.

## Measured baseline and provisioning

The prior full100 execution recovered 89,461,723,864 logical import bytes from
21,046,042,081 zipped bytes. Recovery took 14:12.10. The final btrfs usage was
18.90 GiB in a sparse image with 128 GiB logical capacity.

| Prior operation | Wall time | Peak RSS (KiB) | New treatment |
| --- | --- | ---: | --- |
| 100-batch import probe | 9:11.92 | 11,862,600 | Skip. |
| Aggregate compilation | 7:28.77 | 11,991,888 | Restore exact object. |
| Finite composition | 7:35.07 | 11,840,184 | Restore exact object. |
| New global composition | Unmeasured | Unmeasured | One measured heavy compile. |

The new final process still loads all producer objects. The prior roughly
11.4 GiB peak is context, not a promised upper bound. Provisioning follows the
successful study: Ubuntu 24.04, 128 GiB sparse btrfs image with zstd compression,
24 GiB extra swap, at least 48 GiB observed host free disk before allocation,
a 3,600-second compiler timeout, and 120-minute job limit. There is no
uncompressed fallback on an inadequately provisioned runner.

## Validation and acceptance boundaries

The restorer was exercised locally against both actual accepted ZIPs. All 70
full100 and 41 tail manifest entries passed. Two tail Python bytecode cache
files outside its inner manifest are fixed by the outer ZIP digest,
explicitly enumerated, read for CRC, and never used as proof inputs. Six
recovery controls pass under normal and optimized Python. The workflow parses
and every shell block passes `bash -n`.

`audit_global.py` reuses the accepted tail log auditor for error/admission
detection, type outputs, and axiom whitelisting. It additionally requires the
two actual module imports, four new theorem names, successful input gates,
compiler exit zero, and a nonempty object. This remains compilation acceptance,
not independent replay of the full proof closure.

Diagnostic alternatives are successful exact composition, resource failure,
or an import/interface mismatch. The terminal logs distinguish these outcomes;
no unsupported probability estimates are assigned.
