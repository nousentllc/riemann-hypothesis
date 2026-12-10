# FM-06 W09: real-cutoff explicit formula and global composition

**Status: K accepted, with explicit hypotheses.** The expanded analytic packet accepted 12 modules and 32 named roots. The literal finite + tail + precise-GRH composition accepted three actual-input readbacks and four global conclusions. Its remaining premises are exactly `FM06.W09.Global.MiddlePremises` and `Erdos985.DirichletLNonvanishingRightOfHalf`. All twelve middle fields remain open. No new independent replay or proof of GRH is claimed.

## Report and restart record

- [Technical report — PDF](FM06_W09_Explicit_Formula_2026-12-10.pdf)
- [Editable report — TeX](FM06_W09_Explicit_Formula_2026-12-10.tex)
- [Restart checkpoint](CHECKPOINT.md) and [machine checkpoint](CHECKPOINT.json)
- [Rebuild the report and review its validation](REPORT-BUILD.md)
- [Accepted receipt summary](results.json)
- [Final statement review](STATEMENT-REVIEW.md) and [exact source/readback inventory](STATEMENT-REVIEW.json)
- [Remaining middle interfaces](MIDDLE-INTERFACE-REVIEW.md)
- [Preserved previous research ledger](PRE-EXPLICIT-FORMULA-LEDGER.md)
- [Current research ledger](../../../RESEARCH-LEDGER.md)

The report establishes the actual negative-shift formula for real `x ≥ 1` and `0 < a < 1/2`, with exact weight `(n/x)^a · log(x/n)`, the original character's zero multiplicities, both powered families summable, and the full parity-dependent gamma head. The global equality is for the supplied generating witness and occurs exactly at modulus three; no least-cutoff function is introduced. Quantitative reflected bounds, principal comparison, exceptional-prime/conductor substitution, and the twelve uniform contradictions remain downstream.

## Accepted snapshots

| Study | Run | Source |
| --- | --- | --- |
| Earlier five-module/eleven-root core | [48649456569](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48649456569) | [2b513144fd62eaa8014e0e525b971b55922c0caa](https://github.com/nousentllc/riemann-hypothesis/commit/2b513144fd62eaa8014e0e525b971b55922c0caa) |
| Actual global composition | [48646161154](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48646161154) | [56fb030e970f21fd4ba0858411f5734726104d45](https://github.com/nousentllc/riemann-hypothesis/commit/56fb030e970f21fd4ba0858411f5734726104d45) |
| Expanded twelve-module/32-root analytic packet | [48651132405](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48651132405) | [a3ace2f50ba430066ed5b2bd4b496c9091eb10ea](https://github.com/nousentllc/riemann-hypothesis/commit/a3ace2f50ba430066ed5b2bd4b496c9091eb10ea) |

The expanded inventory includes the earlier core; counts are not additive. All named-root axiom readbacks contain only `propext`, `Classical.choice`, and `Quot.sound`. The retained types state the remaining hypotheses explicitly.

## Evidence custody and replay boundary

[Custody run 48652658126](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48652658126) preserved six exact archives totaling **110,243,721 bytes** at [commit 9ea37b9fc8cceb2be4db4ddf97a05df304a0a6fa](https://github.com/nousentllc/riemann-hypothesis/commit/9ea37b9fc8cceb2be4db4ddf97a05df304a0a6fa). All 114 Git files and 113 manifest checksums were verified. The set contains accepted results and retained failures. [CUSTODY.json](evidence/CUSTODY.json) identifies every archive, source, digest, and selected receipt; [restore_archive.py](evidence/restore_archive.py) reconstructs and verifies complete archives.

K acceptance is terminal Lean compilation plus exact named-root type/axiom audit. R additionally requires acceptance of identical serialized proof bytes by stock Lean and independent verified con-ron. This packet adds no R acceptance. The earlier two-root replay remains scoped to `tailArithmetic` and `noStrictAtThree`; the million-domain replay remains incomplete. The separate 27-cell numerical/endpoint study does not instantiate the twelve original middle fields.

This is a new technical packet. The earlier [W09 continuation report](../W09-Continuation-2026-12-10/README.md), W09 v0.2.1 TeX/PDF, and historical evidence remain intact. No publication deposit or canonical manuscript promotion is implied.
