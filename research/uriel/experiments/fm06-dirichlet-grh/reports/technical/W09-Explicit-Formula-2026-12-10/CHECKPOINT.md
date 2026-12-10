# FM-06 W09 restart checkpoint

Updated 10 December 2026 (America/Detroit). **The real-cutoff explicit formula and the literal finite + tail + precise-GRH global composition are K accepted.** The global theorem still has exactly two explicit premises: `FM06.W09.Global.MiddlePremises` and `Erdos985.DirichletLNonvanishingRightOfHalf`. All twelve middle fields remain open. This checkpoint records no new independent replay acceptance and no proof of GRH.

[Report PDF](FM06_W09_Explicit_Formula_2026-12-10.pdf) · [Editable TeX](FM06_W09_Explicit_Formula_2026-12-10.tex) · [Machine checkpoint](CHECKPOINT.json) · [Receipt summary](results.json) · [Statement review](STATEMENT-REVIEW.md) · [Previous ledger](PRE-EXPLICIT-FORMULA-LEDGER.md)

## Accepted evidence to resume from

| Packet | Terminal run | Immutable source | Accepted inventory |
| --- | --- | --- | --- |
| Core paired formula | [48649456569](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48649456569) | [2b513144fd62eaa8014e0e525b971b55922c0caa](https://github.com/nousentllc/riemann-hypothesis/tree/2b513144fd62eaa8014e0e525b971b55922c0caa/research/uriel/experiments/fm06-dirichlet-grh/ci/w09-negative-shift-families) | 5 modules, 11 named roots |
| Literal global composition | [48646161154](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48646161154) | [56fb030e970f21fd4ba0858411f5734726104d45](https://github.com/nousentllc/riemann-hypothesis/tree/56fb030e970f21fd4ba0858411f5734726104d45/research/uriel/experiments/fm06-dirichlet-grh/ci/w14-wave-b-grh-global) | 3 actual-input readbacks and 4 global conclusions |
| Expanded explicit formula | [48651132405](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48651132405) | [a3ace2f50ba430066ed5b2bd4b496c9091eb10ea](https://github.com/nousentllc/riemann-hypothesis/tree/a3ace2f50ba430066ed5b2bd4b496c9091eb10ea/research/uriel/experiments/fm06-dirichlet-grh/ci/w09-negative-shift-families) | 12 modules, 32 named roots |

The expanded 32-root inventory includes the earlier 11-root core. These counts must not be added. All named roots have only `propext`, `Classical.choice`, and `Quot.sound` in their transitive axiom readbacks. Explicit hypotheses remain hypotheses. Exact source, object, and resource records are in [results.json](results.json), the [statement-review data](STATEMENT-REVIEW.json), and the selected [expanded verdict](evidence/negative-formula-expanded-accepted/selected/verdict.json) and [global verdict](evidence/grh-instrumented-accepted/selected/verdict.json).

## Global statement and remaining assumptions

The actual full100 finite proof and uniform-tail proof are supplied in one Lean environment, with `LLSOutside` obtained from the accepted precise-GRH bridge. They are no longer separate abstract premises of these four global roots:

- `FM06.WaveB.GRHComposition.globalSharp`;
- `FM06.WaveB.GRHComposition.globalSharpEquality`;
- `FM06.WaveB.GRHComposition.globalStrict`;
- `FM06.WaveB.GRHComposition.weakUniversalIffCoefficient`.

Write `C = 2/(log 3)²` and `B(n) = C(log n)²`. Under the two remaining premises, each `n ≥ 3` has a generating natural cutoff `y ≤ B(n)`. The equality root supplies a witness for which `y = B(n)` if and only if `n = 3`. For `n > 3`, a generating witness satisfies `y < B(n)`. The coefficient root proves `Global.WeakUniversal c ↔ sharpConstant ≤ c`. These are existence and supplied-witness statements; this development does not introduce a least-cutoff function. See the exact [global source](https://github.com/nousentllc/riemann-hypothesis/blob/56fb030e970f21fd4ba0858411f5734726104d45/research/uriel/experiments/fm06-dirichlet-grh/ci/w14-wave-b-grh-global/W14WaveBGRHGlobal.lean).

The precise external proposition is:

```lean
∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
  1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) →
    DirichletCharacter.LFunction χ s ≠ 0
```

No provider proving this proposition is imported. `MiddlePremises` has twelve direct exclusions, each of the form `∀ n, Li ≤ log n → log n ≤ Ui → ¬ generationFails n yi`; the exact triples, cutoffs, and smoothing strings are recorded in [CHECKPOINT.json](CHECKPOINT.json). None was filled by the new formula.

## Accepted analytic formula

For nonzero modulus `N`, primitive nonprincipal character `χ`, real `x ≥ 1`, `0 < a < 1/2`, and the same explicit GRH proposition, let `m_ρ` be the analytic multiplicity of a zero `ρ` of `completedLFunction χ`, `m_k = 2k + parity(χ)`, and `Hχ = Lχ′/Lχ`. The accepted normalized identity is:

```text
Sχ(x,a) = ∑_{0 ≤ n ≤ floor(x)} Λ(n) · χ(n) · (n/x)^a · log(x/n)

Sχ(x,a) = −∑_ρ m_ρ · x^ρ/(ρ+a)²
          −∑_{k ≥ 0} x^(−m_k)/(a−m_k)²
          −x^(−a) · [Hχ(−a) · log x + Hχ′(−a)].
```

The final root is `FM06.W09.NegativeShift.normalizedUnpairedNegativeShiftIdentity`. Both powered families are explicitly `Summable`. The derivative is the complex derivative in the argument `s`, evaluated at `−a`. The finite weight uses a real power cast into `ℂ`; all zeros and multiplicities belong to the same character. The gamma sum includes `k = 0`, whose term is `1/a²` in even parity and `x^(−1)/(1−a)²` in odd parity. The n = 0 summand vanishes; when x is an integer, the n = x endpoint also vanishes. A differently encoded strict-cutoff sum still needs its exact interface adapter. The proved range covers the twelve controlling parameters; it does not establish the full `0 < a < 1` range. These findings are supported by the [accepted 32-root readback](evidence/negative-formula-expanded-accepted/selected/W09ContinuationAudit.log) and [statement review](STATEMENT-REVIEW.md).

The packet also establishes the real Perron support, both convergence/interchange packages, the paired identity, negative-strip gamma/L factorization, and the own-character derivative identities. Factorization on `−1 < Re(s) < 0` is unconditional under the character hypotheses. The final character formulas retain the precise GRH premise. They add no unresolved convergence premise.

## Ordered mathematical gates

1. Apply the accepted `fails_iff_primitiveCost` witness to generation failure. Discharge conductor nonzero, primitive/nonprincipal, prime-order, and exact-cutoff conditions before applying the formula at the conductor.
2. Prove a principal/zeta comparison for the same real weight. Reflect and quantitatively bound `Hχ(−a)`, `Hχ′(−a)`, and the powered zero/gamma sums, retaining the finite gamma head.
3. Prove the eligible-prime prime-power defect and actual phase/order estimates. Substitute the accepted conductor log budget with a justified nonnegative analytic coefficient and the exact prime-budget optimization.
4. Preserve every exact decimal input and real cell cutoff. Establish a uniform contradiction over each complete closed logarithmic interval, both parities, and all admissible obstruction witnesses; fill all twelve `MiddlePremises` fields. The [middle-interface review](MIDDLE-INTERFACE-REVIEW.md) gives the exact chain; its historical candidate-status paragraphs are superseded by the accepted receipts.
5. Construct `MiddlePremises` from the same precise GRH proposition, then recompose and audit the four global roots with that actual proof. The intended conditional global result would then retain only the external GRH premise.

The separate 27-cell study remains numerical and elementary endpoint/coverage preparation. It does not fill or replace the twelve controlling fields.

## Replay and preservation gates

No R result was added. The retained W09 R result covers only `FM06.W09.TailAdapter.tailArithmetic` and `FM06.W09.SharpAssembly.noStrictAtThree`, using the same 161,975,723 serialized bytes in [run 48528340023](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48528340023). It does not cover these new analytic or global roots. The million-domain replay remains incomplete: its retained 300-second probe exited 124, with 62,752 of 136,041 parsed declarations checked at the last observation. The earlier stock-checker cancellation cause remains unconfirmed; partial progress is not a completion forecast. See the [previous ledger](PRE-EXPLICIT-FORMULA-LEDGER.md).

Next, export the actual analytic roots and obtain stock-Lean and source-built verified con-ron terminal verdicts on identical bytes. Export and replay the actual global closure separately under a measured resource budget. Complete the separate million-domain replay without relabeling its retained incomplete attempts.

Six exact archives, **110,243,721 bytes**, are preserved by [custody run 48652658126](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48652658126) at [commit 9ea37b9fc8cceb2be4db4ddf97a05df304a0a6fa](https://github.com/nousentllc/riemann-hypothesis/commit/9ea37b9fc8cceb2be4db4ddf97a05df304a0a6fa). Root verified all 114 Git files and 113 manifest checksums. Use [CUSTODY.json](evidence/CUSTODY.json), [CUSTODY-SHA256SUMS](evidence/CUSTODY-SHA256SUMS), and [restore_archive.py](evidence/restore_archive.py). Custody authenticates bytes; K and R require their separate scientific receipts. The public runtime transport is excluded from this six-archive custody set.

## Retained failed attempts

The previous lost-runner attempt 48535167521 remains an unaccepted attempt with undetermined underlying cause. Instrumented attempt 48644212377 was rejected by its hard-OOM control before production acceptance; the fixture's soft threshold was repaired without changing production limits. Analytic attempts 48644212694 and 48646161151 retained five identity unfolding errors; explicit function equalities and local alias rewriting repaired proof bodies without changing theorem statements. Exact failed archives and local development records remain preserved. Successful later receipts do not retroactively change those attempts' outcomes.

The accepted global compile used 9:04.96 wall time and 12,009,040 KiB peak RSS; bounded process and cleanup verdicts passed. In the expanded hosted packet the largest module peak was 7,478,100 KiB and the slowest module compile was 7.399 seconds. These are measured runs, not portable resource guarantees.
