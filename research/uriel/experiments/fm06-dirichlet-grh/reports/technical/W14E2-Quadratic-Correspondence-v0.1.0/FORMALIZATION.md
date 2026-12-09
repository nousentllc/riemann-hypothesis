# W14E.2 proof-engineering handoff

The arithmetic audit is accepted at N level; the local and enumerator Lean files are candidates. See [formalization protocol](../../../ci/w14-quadratic-correspondence/PROTOCOL.md), [local source](../../../ci/w14-quadratic-correspondence/LocalQuadratic.lean), [enumerator source](../../../ci/w14-quadratic-correspondence/SignedEnumerator.lean). These proofs target 12 and 23 named roots, respectively, including definitions and controls. The complete global signed fundamental-discriminant correspondence, executable bit specification and formal 10M exclusion remain unclosed. Preserve the candidate source and any failed logs rather than collapsing failure into a proof claim.

Next: 1. Read both job receipts and repair exact failed declarations without altering targets. 2. Establish CRT factorization and local primitivity of arbitrary conductor characters. 3. Prove exact odd-prime square-residue and 2-adic sign transport by pinned reciprocity. 4. Establish exact signed fundamental-bit interpretation and scalable certified producer/checker refinement. 5. Bind complete signed enumeration to W06 inverse obstruction and W14 odd branch on W09's eight bands. 6. Independently replay accepted roots. No promotion of the canonical monograph.

## First run: failure preserved

Run [48423714217](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48423714217), source `99f9e1768a7ddfe8faa27c80282ada66c775fa7b`. Local job 148731562966: two errors at lines 40–41 (prime-power instance transport; unknown unqualified characteristic lemma). Other roots printed, but full gate failed. Enumerator job 148731562606: two errors at lines 24 and 99 (unreduced `if True`; wrong direction of `Nat.le_div_iff_mul_le`). Existing WheelArithmetic dependency passed. Partial axiom readbacks and concrete controls are diagnostic only; no K/R promotion. Repair the exact source, preserve old logs, rerun. The explicit audit classification change for proof-only quantified unit cases is recorded in the CI protocol; executable no-choice gate remains unchanged.

## Repaired run: accepted scoped K gate

[Run 48424341763](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48424341763), source commit `86fc3ca95a5cd26d3ccff1ef72978711739c1e03`. Both jobs finished successfully and emitted PASS with exact root inventories. [Machine-readable kernel receipt](KERNEL-RECEIPT.json) preserves every root's axiom list, source SHA-256 and artifact ID as read from the terminal job logs.

| Layer | Audited declarations | Source SHA-256 | Artifact |
| --- | ---: | --- | --- |
| enumerator | 23 | `a09acd57ce530ddf1e27e544d97da248164c7ec9b89c4e86ecf90e1df8463fca` | [16342204174](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48424341763/artifacts/16342204174) |
| local | 12 | `3d73deb6fff04db064f31dda693709aa6010ed0341e439b7e91a84c7115b9545` | [16344775701](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48424341763/artifacts/16344775701) |

35 newly named declarations (including definitions and controls); prior 318 → 353 total audited; R stays 175. Axiom audits accept only standard Lean axioms or subsets. Executable no-choice controls passed; the two proof-only unit-case statements use the standard mathematical whitelist, as explicitly recorded in the protocol. No independent con-ron export replay of these new roots. No claim of complete global quadratic character/discriminant correspondence or W09 finite coverage in Lean. The earlier failure remains an immutable receipt. CI binary artifacts are retention-limited; the receipt is not a substitute for a durable archive of the binaries.
