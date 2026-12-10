# W09 tail interface and sharpness assembly study

## Purpose

Compile the connection from the accepted uniform arithmetic theorem to the
exact `FM06.W09.Global.TailArithmetic` interface. Then check the equality,
strictness, and optimal-coefficient consequences of the existing global
envelope without adding any analytic hypothesis as a Lean axiom.

These files are a proposed study protocol. Acceptance requires terminal
compiler output, nonempty compiled modules, and a passing receipt audit.
The Python control tests are tests of that audit, not proofs of the Lean
statements. Independent proof replay is a separate acceptance gate.

## Inputs

The source review used research commit
`8f5dd5fa3c2b69c8ffb8a5b6f67db03128cde1f3` in
`nousentllc/riemann-hypothesis`. Compile with Lean 4.35.0 and the existing
mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`.

| Input source | Git blob | SHA-256 |
| --- | --- | --- |
| `ci/w09-global-envelope/W09GlobalEnvelope.lean` | `4d4ffea0e4d79cc5e390f9c2d2c2096a3c0e937c` | `8d7c0d7bffe160825aab40cae2a708c0230f64ca5534dc4de67983b0c48aed4b` |
| `ci/w09-global-envelope/W09CoefficientLower.lean` | `351441354529a60d62a9446bfe81767356481c46` | `702204f1acc510beb344c29d5c72f09709c713ff2d984b3d9f9037f57bd22b00` |
| `ci/w09-uniform-lls-tail/W09UniformTail.lean` | `d161a2b0c444ce469f538744c845706ca17ee00f` | `44fb69589d55a7f588c64e95c2d06215af87b009ee4ea9561e41a421039f77e7` |

Paths above are relative to
`research/uriel/experiments/fm06-dirichlet-grh/`.
The uniform comparison and the global envelope use the same expression after
unfolding the two definitions of `llsB` and `Global.llsBound`; no numerical
approximation or change of bound occurs in the adapter.

## Checked roots

| Module / root | Intended content |
| --- | --- |
| `W09TailAdapter.tailArithmetic` | Actual proof of `Global.TailArithmetic`, with no proposition premise. |
| `W09TailAdapter.tailSharp` | Tail generation from the exact external `LLSOutside` proposition. |
| `W09TailAdapter.globalSharp` | Global sharp witness with `FinitePremise`, `MiddlePremises`, and `LLSOutside` explicit. |
| `W09SharpAssembly.sharpWitnessEquality` | A sharp witness has equality exactly when the modulus is three. |
| `W09SharpAssembly.globalSharpEquality` | Conditional global witness with equality iff `n = 3`. |
| `W09SharpAssembly.globalStrict` | Conditional strict bound for every `n > 3`. |
| `W09SharpAssembly.weakUniversalIffCoefficient` | Conditional `WeakUniversal c ↔ sharpConstant ≤ c`. |
| `W09SharpAssembly.noStrictAtThree` | Unconditional impossibility of a generating cutoff strictly below the sharp bound at three. |

The actual fully qualified names appear in `targets.txt`; all eight have
explicit `#check` and `#print axioms` commands. `sharpConstant` is
`2 / (Real.log 3)^2`. The equality result concerns the witness in the existing
interface. No least-cutoff function is defined in this study.

The core adapter can be compiled first. The sharpness module depends only on
that adapter and the already imported source; it does not import the
100-batch finite aggregate.

## Execution

Prepare the existing pinned Lean project, build its accepted prerequisites,
and place `W09GlobalEnvelope.olean` and `W09UniformTail.olean` in its root.
Their transitive imports must remain resolvable in that project. Use a separate
receipt directory, outside the source directory:

```bash
bash check_tail.sh /path/to/prepared/lean /path/to/receipt full
```

For the three core roots alone, replace `full` with `tail-only`. The runner
records compiler version, source bytes, object bytes, each compiler log,
resource measurements, the combined terminal log, auditor-control results,
the audit verdict, and SHA-256 hashes. The supervising workflow must retain
its pinned dependency setup and process exit status.

`audit_tail.py` derives the diagnostic handling from the accepted Wave C
endpoint auditor. It rejects error diagnostics, admitted proofs, missing or
duplicated axiom/type outputs, target inventory changes, and dependencies
beyond `propext`, `Classical.choice`, and `Quot.sound`. Benign compiler
warnings are reported. Fourteen unit controls cover these cases, including
normal and optimized Python execution.

## Acceptance and remaining scope

Three possibilities guide this bounded study: the existing uniform theorem
closes the global interface directly; the interface needs a conservative
elaboration repair; or a substantive mismatch prevents the connection.
Only actual compiler receipts can distinguish them operationally.

A passing run discharges the arithmetic-tail premise and proves the listed
conditional consequences. `MiddlePremises` and `LLSOutside` remain explicit.
`FinitePremise` is deliberately an argument of this lightweight adapter:
the separate accepted full100 theorem supplies it, and a combined import of
those actual proof bytes is a subsequent composition/replay gate. This study
does not certify the middle analytic exclusions, formalize GRH, or replace
the outstanding independent replay.
