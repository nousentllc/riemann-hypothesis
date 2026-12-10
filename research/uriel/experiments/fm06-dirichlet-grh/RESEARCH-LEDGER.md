# FM-06 authoritative research ledger

Updated 10 December 2026 (America/Detroit). This register supersedes the pending global-join and explicit-formula status in the [preserved previous ledger](reports/technical/W09-Explicit-Formula-2026-12-10/PRE-EXPLICIT-FORMULA-LEDGER.md). Earlier receipts retain their exact historical scopes. The current [TeX/PDF report](reports/technical/W09-Explicit-Formula-2026-12-10/README.md), [restart checkpoint](reports/technical/W09-Explicit-Formula-2026-12-10/CHECKPOINT.md), and [machine checkpoint](reports/technical/W09-Explicit-Formula-2026-12-10/CHECKPOINT.json) record the accepted sources and remaining obligations.

## Current result

**The literal finite + tail + precise-GRH global composition and the actual real-cutoff negative-shift explicit formula are K accepted.** The global composition now supplies `FinitePremise` and `TailArithmetic` from their actual accepted proof objects and derives `LLSOutside` through the precise GRH bridge. Its only remaining explicit premises are:

1. `FM06.W09.Global.MiddlePremises`;
2. `Erdos985.DirichletLNonvanishingRightOfHalf`.

All twelve middle-cell exclusions remain open. The new analytic packet proves the exact weighted identity and its required convergence, differentiation, and normalization interfaces; it does not yet prove the numerical exclusions. No GRH provider was introduced and GRH was not proved. No new independent replay result was added.

Under the two global premises, there exists a generating natural cutoff `y ≤ C(log n)²` for every `n ≥ 3`, where `C = 2/(log 3)²`. The equality theorem supplies a witness with equality exactly when `n = 3`; strictness is supplied for `n > 3`. The coefficient equivalence is `Global.WeakUniversal c ↔ sharpConstant ≤ c`. These are existence and supplied-witness statements, with no least-cutoff function. The exact four conclusions and three actual-input readbacks are retained in [global run 48646161154](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48646161154), at [source 56fb030e970f21fd4ba0858411f5734726104d45](https://github.com/nousentllc/riemann-hypothesis/tree/56fb030e970f21fd4ba0858411f5734726104d45/research/uriel/experiments/fm06-dirichlet-grh/ci/w14-wave-b-grh-global).

## Evidence classes and counts

C denotes mathematical derivation; N bounded exact or directed numerical computation; K terminal stock Lean compilation with named-root type and transitive-axiom audits; R acceptance of identical serialized proof bytes by stock Lean and independent verified con-ron; O an open obligation. Custody authenticates retained bytes and supplies neither K nor R by itself. All new accepted root readbacks list only `propext`, `Classical.choice`, and `Quot.sound`. An explicit proposition argument remains a hypothesis even with that axiom list.

The expanded 32-root analytic inventory includes the earlier 11-root core, including three recompiled support roots. The global seven-root audit comprises three actual inputs and four global conclusions. These counts are not added to one another or to transitive declarations. The retained two-root R result remains a subset of the older tail/sharpness packet.

## Accepted frontier

| Track | Accepted scope | Remaining boundary |
| --- | --- | --- |
| Full100 finite assembly | K: all 100 imports, `completeOdd`, and actual `OddPremise`/`FinitePremise`; [48514539474](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48514539474). | Actual 10M aggregate independent replay. |
| Tail and sharpness | K: eight roots; [48526813646](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48526813646). | Retain each root's exact conditional or unconditional type. |
| Earlier finite + tail composition | K: four global roots with actual finite/tail inputs; [48528784090](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48528784090). | This historical snapshot retains `MiddlePremises` and `LLSOutside`. |
| Precise GRH bridge and conductor saving | K: exact LLS result, representation/composition adapters, and three conductor/log-budget lemmas; [48534115645](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48534115645). | GRH remains external. Analytic coefficient and prime-budget substitutions still require proof. |
| Negative-shift support | K: `zeroGeometry`, `gammaGeometry`, `pairDomination`; [48544998650](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48544998650). | Existential domination supports convergence; it does not supply cell-specific numerical constants. |
| Core paired formula | K: 5 modules/11 roots; [48649456569](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48649456569), [source 2b513144fd62eaa8014e0e525b971b55922c0caa](https://github.com/nousentllc/riemann-hypothesis/commit/2b513144fd62eaa8014e0e525b971b55922c0caa). | Included within the expanded packet below. |
| Expanded explicit formula | K: 12 modules/32 roots; [48651132405](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48651132405), [source a3ace2f50ba430066ed5b2bd4b496c9091eb10ea](https://github.com/nousentllc/riemann-hypothesis/commit/a3ace2f50ba430066ed5b2bd4b496c9091eb10ea). | Principal comparison, reflected numerical bounds, defect/conductor substitution, all twelve exclusions, and R remain open. |
| Literal finite + tail + precise GRH | K: three actual-input readbacks and four global conclusions; [48646161154](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48646161154). | Exactly `MiddlePremises` and precise external GRH remain; no new global R. |
| Retained small actual replay | R: `tailArithmetic` and `noStrictAtThree`; [48528340023](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48528340023), 161,975,723 unchanged export bytes. | No new global, analytic, million-domain, or 10M replay follows. |
| Million-domain replay | Authenticated stream preserved; bounded con-ron probe incomplete. | No terminal R verdict. Earlier stock-checker cancellation cause remains unconfirmed. |
| Separate 27-cell preparation | N at 256/384 bits and directed integers; 30 elementary endpoint/coverage roots K in [48516702825](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48516702825). | Its analytic exclusions and global alternative remain separate from the twelve controlling fields. |
| Earlier studies and controls | Prior W03/W06/W07/W11/W12/W14 results and corrected cleanup controls retain their recorded scopes. | Detailed historical obligations remain in the preserved ledger and earlier reports. |

## What the analytic gate proves

For primitive nonprincipal character `χ` modulo nonzero `N`, real `x ≥ 1`, `0 < a < 1/2`, and the precise external GRH proposition, set `Hχ = Lχ′/Lχ` and `m_k = 2k + parity(χ)`. Let `m_ρ` denote the analytic multiplicity of a zero `ρ` of `completedLFunction χ`. The accepted identity is:

```text
Sχ(x,a) = ∑_{0 ≤ n ≤ floor(x)} Λ(n) · χ(n) · (n/x)^a · log(x/n)

Sχ(x,a) = −∑_ρ m_ρ · x^ρ/(ρ+a)²
          −∑_{k ≥ 0} x^(−m_k)/(a−m_k)²
          −x^(−a) · [Hχ(−a) · log x + Hχ′(−a)].
```

Both powered families are explicitly summable. The formula preserves the original character's zero multiplicities, the real ratio power, the real cutoff, and the entire gamma family. Its `k = 0` term is `1/a²` for even parity and `x^(−1)/(1−a)²` for odd parity. `Hχ′` is the complex derivative in the argument, evaluated at `−a`. A separate positive-shift gamma-tail bound cannot omit this head.

The proof includes real Perron support, zero/gamma family convergence and integral interchange, paired normalization, unconditional negative-strip gamma/L factorization, direct own-character square-sum differentiation, gamma recurrence and difference series, and exact algebraic unpairing. No unresolved convergence hypothesis was added to the final character identities. The [final statement review](reports/technical/W09-Explicit-Formula-2026-12-10/STATEMENT-REVIEW.md) checked all 32 elaborated readbacks and the twelve accepted source/object identities. The review was performed by collaborating agents: the family and two gamma modules received self-review, and the other nine were reviewed by a different agent. This is neither independent human peer review nor independent proof-byte replay.

The n = 0 summand vanishes; when x is an integer, the n = x endpoint also vanishes. A differently represented strict-cutoff definition still needs an adapter. The parameter range covers the twelve original smoothing inputs, including their exact longer decimal strings; it does not establish the paper's full `0 < a < 1` range. The nonprincipal identity cannot establish a principal/zeta comparison by substituting the principal character.

## Exact remaining mathematical task

Each field of `FM06.W09.Global.MiddlePremises` is a universal exclusion over its complete closed logarithmic interval. The exact twelve triples and smoothing strings are retained in the [machine checkpoint](reports/technical/W09-Explicit-Formula-2026-12-10/CHECKPOINT.json); all twelve statuses are O. The next bridge should construct that structure from the same precise GRH hypothesis, without introducing another analytic premise.

1. **Connect the obstruction witness.** Apply the accepted `fails_iff_primitiveCost` theorem to generation failure, obtain the primitive prime-order character and conductor dividing the obstruction cost, and discharge the modulus/character side conditions. Connect the exact real cell cutoff to its natural exclusion cutoff.
2. **Close the analytic inequalities.** Prove the principal/zeta comparison with the same weight, reflect and bound the negative logarithmic derivatives, and obtain the explicit powered-zero and powered-gamma estimates required by the certificate. Equality and summability alone are insufficient.
3. **Close the arithmetic-to-analytic defect.** Prove the eligible-prime prime-power and phase/order inequalities, distinguish conductor primes from suppressed primes, and apply the accepted conductor-saving budget with its justified nonnegative coefficient and exact optimization.
4. **Fill every cell.** Retain all decimal digits and establish each uniform contradiction for the full closed interval, both parities, and every admissible obstruction witness. Reuse the accepted endpoint, coverage, and `middleAssembly` interfaces after the actual exclusions are supplied.
5. **Recompose the conditional theorem.** Supply the resulting actual `MiddlePremises` proof to the four global roots and re-audit their exact types. The precise GRH proposition should then be the sole remaining external premise.

The [middle-interface review](reports/technical/W09-Explicit-Formula-2026-12-10/MIDDLE-INTERFACE-REVIEW.md) gives the detailed missing chain. Its old candidate-status descriptions are superseded by the final statement review and terminal receipts; its downstream interface analysis remains applicable. The separate 27-cell route does not instantiate the twelve-field structure automatically.

## Replay gates

The new analytic and global verdicts record independent replay as `NOT_RUN`. Next, export actual analytic proof values and obtain stock-Lean and source-built verified con-ron terminal verdicts on identical serialized bytes, with an exact root inventory. Export and replay the actual global closure separately under a measured resource budget. Retain the million-domain replay as an independent task until its own terminal acceptance exists.

The retained million probe ran for 300.028 seconds and exited 124. At the last observation it had checked 62,752 of 136,041 parsed declarations, with peak RSS 1,186,324 KiB. This is incomplete evidence, not R or a linear completion forecast. The prior two-root R result and checker provenance remain in the [previous ledger](reports/technical/W09-Explicit-Formula-2026-12-10/PRE-EXPLICIT-FORMULA-LEDGER.md).

## Terminal resources, repairs, and custody

The successful global compiler ran for **9:04.96**, with **12,009,040 KiB** peak RSS and 2,492,673 major faults. Its bounded process, seven-root audit, and cleanup verdicts passed. The expanded analytic gate compiled every module and the audit with exit zero; its slowest module compile was 7.399 seconds and highest module peak was 7,478,100 KiB. Full receipts are in [results.json](reports/technical/W09-Explicit-Formula-2026-12-10/results.json). These are observed resource measurements for the pinned environment.

The former global run 48535167521 remains a lost-communication failure with no final proof artifact and an undetermined underlying cause. Instrumented run 48644212377 correctly rejected a hard-OOM fixture that was throttled below its hard cap and reached its time bound; the fixture's soft threshold was repaired while production limits remained unchanged. Analytic runs 48644212694 and 48646161151 retained the five higher-order family-unfolding failures. Explicit function equalities and a local completed-L alias rewrite repaired the proof bodies without changing the statements. Local gamma elaboration failures and their successful repairs also remain in the development record. Earlier failed cleanup, cast, parser, and timing-wrapper attempts retain their recorded history.

Six exact archives totaling **110,243,721 bytes** are preserved at [custody commit 9ea37b9fc8cceb2be4db4ddf97a05df304a0a6fa](https://github.com/nousentllc/riemann-hypothesis/commit/9ea37b9fc8cceb2be4db4ddf97a05df304a0a6fa), following [workflow 48652658126](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48652658126). Root verified all 114 Git files and 113 manifest checksums, including accepted and failed artifacts. [CUSTODY.json](reports/technical/W09-Explicit-Formula-2026-12-10/evidence/CUSTODY.json) records each exact archive identity and any absent selected receipt. This custody set excludes the portable runtime and leaves the earlier archive sets unchanged.

## Publication continuity

The original W09 v0.2.1 report remains in Git with TeX and PDF. The prior W09 continuation, original monograph versions, deposited work, and historical receipts retain their scopes. This new packet adds an editable TeX report, PDF, checkpoint, exact evidence, and review records; it does not imply a publication deposit or canonical manuscript promotion. W14F record coverage, W08/W10 reproduction, prior-art, specialist-review, and provider-adequacy obligations retain the separate statuses and scopes recorded in the historical ledger; this packet claims no closure of those tracks.

[Reports](reports/README.md) · [Current report](reports/technical/W09-Explicit-Formula-2026-12-10/README.md) · [Current checkpoint](reports/technical/W09-Explicit-Formula-2026-12-10/CHECKPOINT.md) · [Preserved prior ledger](reports/technical/W09-Explicit-Formula-2026-12-10/PRE-EXPLICIT-FORMULA-LEDGER.md)
