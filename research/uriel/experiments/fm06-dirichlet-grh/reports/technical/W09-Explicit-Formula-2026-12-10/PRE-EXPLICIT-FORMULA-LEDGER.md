# FM-06 authoritative research ledger

Updated 10 December 2026, 07:49:35 EST. This register supersedes earlier pending status prose. The [previous ledger](reports/technical/W09-Continuation-2026-12-10/PRE-CONTINUATION-LEDGER.md), [Wave B recovery checkpoint](reports/technical/Wave-B-2026-12-10/RECOVERY-CHECKPOINT.md), and all dated receipts retain their historical scope. The continuation's [TeX/PDF report](reports/technical/W09-Continuation-2026-12-10/README.md) and [checkpoint](reports/technical/W09-Continuation-2026-12-10/CHECKPOINT.md) identify exact current source and evidence.

## Accepted continuation

**W09 continuation · 10 December 2026.** Lean accepted the actual full100 finite proof joined to the uniform-tail proof, with equality at modulus three, strictness above three, and the sharp-coefficient equivalence. The exact GRH-to-`LLSOutside` bridge, three conductor-saving lemmas, and three grouped negative-shift support lemmas also passed. The literal GRH-specialized global join in run 48535167521 ended without acceptance after the hosted runner lost communication. Its final compile produced no retained verdict or proof artifact; the separately accepted finite/tail result and GRH bridge remain distinct accepted results. The twelve middle-cell exclusions remain open. Stock Lean and source-built verified con-ron independently accepted one unchanged export containing the two unconditional roots `tailArithmetic` and `noStrictAtThree`; that replay does not cover the new global roots. The million-domain stream is preserved, but its bounded diagnostic replay remains incomplete.

The new statements concern existence of a generating natural cutoff. Equality is for the supplied witness and occurs exactly at modulus three. No least-cutoff function was introduced in this continuation. The coefficient is `sharpConstant = 2 / (Real.log 3)^2`.

## Evidence classes

C denotes mathematical derivation; N bounded exact or directed numerical computation; K terminal stock Lean compilation with named-root type and transitive-axiom audits; R acceptance of identical serialized proof bytes by stock Lean and independent verified con-ron; O an open obligation. Custody authenticates retained bytes and does not itself establish K or R. All newly accepted roots have only `propext`, `Classical.choice`, and `Quot.sound` in their axiom readbacks. Explicit hypotheses remain hypotheses even when no extra axiom is listed.

Historical root inventories are not added to new input readbacks or transitive declarations to create a new total. The two independently replayed roots are a subset of the eight tail/sharpness roots, not eight independently replayed theorems.

## Current accepted frontier

| Track | Accepted scope | Remaining boundary |
| --- | --- | --- |
| Original full100 finite assembly | K: all 100 batch imports, `completeOdd`, actual `OddPremise`/`FinitePremise`; run 48514539474. | Independent replay of the 10M aggregate and new combined endpoints. |
| Tail interface and sharpness assembly | K: eight roots, run 48526813646. `tailArithmetic` and `noStrictAtThree` are unconditional. | Four abstract global conclusions retain their documented premises. |
| Actual finite + tail | K: four new global roots and two actual-input readbacks, run 48528784090. `FinitePremise` and `TailArithmetic` are supplied by their actual proofs. | `MiddlePremises` and `LLSOutside` remain in these types. |
| GRH-to-LLS bridge | K: exact upstream LLS Theorem 1.1 and two representation/composition adapters, run 48534115645. | `Erdos985.DirichletLNonvanishingRightOfHalf` remains explicit; no GRH provider imported. |
| Conductor saving | K: three roots, independently compiled and also included in the six-root analytic audit, run 48534115645. | Explicit formula, exceptional-prime bounds, and all twelve cell exclusions. |
| Negative-shift support | K: `zeroGeometry`, `gammaGeometry`, and `pairDomination`, run 48544998650; exact accepted archive and failed predecessor preserved. | Critical-line equality remains an explicit input. Family summability, interchange, the full identity, and middle exclusions remain open. |
| Actual finite + tail + precise GRH | **Not accepted**, terminal run 48535167521 failed before its compiler timeout; no final artifact or verdict retained. | Joint compilation and exact audit remain open. The separate accepted bridge does not supply a terminal joint receipt. |
| Small actual proof replay | R: `tailArithmetic` and `noStrictAtThree`, run 48528340023; 161,975,723 unchanged export bytes. | No global, million-domain, ten-million-domain, or LLS replay follows from this result. |
| Million-domain replay | Original cancelled stream fully recovered and authenticated; bounded source-built con-ron probe incomplete at 300 seconds. | No terminal R verdict. The old stock-checker cancellation cause remains unconfirmed. |
| Cleanup | Corrected 10-unit/3-live controls pass, run 48528339887; real finite+tail production cleanup passes. | Earlier busy-unmount and ineffective holder diagnostic attempts remain recorded. |
| Wave C preparation | N at 256/384 bits and directed integers; 30 elementary endpoint/coverage roots K in run 48516702825. | Analytic exclusions and any separate 27-cell global route; original twelve-cell route remains control. |
| Earlier character/finite studies | Previously accepted W03/W06/W07/W11/W12 and W14 proofs/replays retain their exact scopes. | The prior ledger remains the detailed historical inventory. |

## Exact remaining mathematical task

The [middle roadmap](reports/technical/W09-Continuation-2026-12-10/MIDDLE-ROADMAP.md) and [next explicit-formula contract](reports/technical/W09-Continuation-2026-12-10/EXPLICIT-FORMULA-START.md) identify twelve fields in `MiddlePremises`. The existing inverse-obstruction development already connects generation failure to a primitive prime-order character whose obstruction cost divides the modulus. The new conductor lemmas prove the logarithmic saving from distinct exceptional primes.

The next substantive lemma is the smoothed explicit formula for a real cutoff and the W09 weight `(n/x)^a * log(x/n)`. All twelve controlling input values satisfy `0 < a < 1/2` exactly (range `11/50` to `23/50`), so the existing domination theorem's strict real-part bound is sufficient for these cells. The new support lemmas establish the relevant zero/gamma geometry and pointwise pair bounds; they do not establish family summability or interchange. The existing upstream shifted identity assumes a natural cutoff and a shift greater than one; the W09 Mellin kernel needs shift `-a`. A direct specialization is unavailable. The continuation must account for the double pole, zero multiplicities, parity-dependent trivial zeros, reflected derivatives, and exact exceptional-prime estimates before using the directed numerical inequalities to derive the twelve contradictions. The original decimal strings, including their long decimal tails, are retained without rounding in the parameter readback.

The precise external GRH proposition is:

```lean
∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
  1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) →
    DirichletCharacter.LFunction χ s ≠ 0
```

It remains an argument to `llsOutsideOfGRH`. This continuation neither proves it nor imports a provider that supplies it. The final conditional sharp theorem is not an unconditional proof of the sharp global bound.

## Terminal evidence and resources

| Study | Run | Accepted measurements |
| --- | --- | --- |
| Tail and sharpness | [48526813646](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48526813646) | Eight audited roots; individual tail/sharpness compiles about 4.2 seconds each. |
| Actual finite + tail | [48528784090](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48528784090) | New global compile 8:16.64; peak 11,034,968 KiB RSS; cleanup PASS. |
| Exact analytic bridge + conductor | [48534115645](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48534115645) | 149 accepted modules: 147 authenticated reused modules, two freshly compiled. Six-root build 6.02 seconds; 7,437,560 KiB RSS. Independent conductor compile 4.04 seconds; 7,381,360 KiB RSS. |
| Negative-shift support | [48544998650](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48544998650) | Three grouped roots; estimates compile 4.55 seconds/7,414,612 KiB RSS; audit 3.58 seconds/7,380,632 KiB RSS. |
| Small dual replay | [48528340023](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48528340023) | Stock 26.86 seconds/359,280 KiB; source-built con-ron 4.70 seconds/246,780 KiB; 27,100 declarations. |
| Million bounded diagnostic | Local recorded probe | 300.028 seconds, exit 124, 62,752 of 136,041 parsed declarations checked at the last progress observation; peak 1,186,324 KiB RSS. Incomplete. |

The source-built con-ron revision is `27711c4d1d27fbde2db91f499705f6bb8f504dde`; its retained executable SHA-256 is `dfaa167dd8f13b81cdde903d6d736752817a58202bc1d0eb4f2c2c99dc9c5f74`. The million probe used this binary, two jobs, a 300-second time budget, and a 6 GiB address-space limit. Progress was active with no observed allocation failure. That diagnoses the new bounded probe only, not the older stock-checker cancellation; progress percentage is not a reliable linear completion forecast.

## Retained failures and audit repairs

1. Original full100 run 48514539474 accepted the science and uploaded evidence, then failed ordinary unmount. Its workflow remains failed; the new production cleanup succeeded independently.
2. Cleanup control run 48527344449 exposed an ineffective `fuser -vm --` diagnostic. The corrected command and live holder-PID assertion passed in 48528339887. No holder process is killed and no force/lazy unmount is used.
3. Analytic run 48530310104 compiled the LLS theorem and adapters but failed two Nat-to-Real product coercions in the conductor proof. Explicit casts repaired the proof without changing its statement.
4. Analytic run 48533010352 compiled all 149 modules but failed the audit parser on implicit binders. The corrected exact-root type recognizer passed 17 auditor controls and final run 48534115645. No Lean theorem changed in that repair.
5. The local million probe's first timing wrapper stopped before checker startup because GNU time was absent. The actual single checker execution used Python child-resource accounting, explicitly labeled in its retained receipt.
6. Negative-shift run 48544268447 failed a Nat-to-complex real-part cast rewrite. Changing the rewrite order repaired the proof without changing any theorem statement or audit target; run 48544998650 passed. Both exact archives are retained.
7. GRH global run 48535167521 failed at 12:28:38 UTC (07:28:38 EST), 51 minutes 4 seconds after the heavy step began, before its configured 60-minute compiler bound. GitHub's live annotation states that the hosted runner lost communication with the server; the underlying cause remains undetermined. The last step marker remained stale as `in_progress`, while the authoritative run/job state was terminal failure. Preservation, cleanup, and upload did not run. The terminal metadata and browser-read failure annotation are retained separately; there is no final compiler, resource, axiom, or cleanup verdict for this attempt. Neither out-of-memory failure nor a compiler timeout is established.

## Ordered next work

1. Establish the remaining family summability and interchange bounds, then the negative-shift, real-cutoff smoothed explicit formula and reflected-derivative bound. Reuse the accepted inverse-obstruction, conductor, and negative-shift support results. Design a resource-instrumented retry of the literal GRH global join from its actual terminal failure evidence.
2. Connect exceptional-prime phase estimates, exact top-k saving, and directed enclosures to each of the twelve `MiddlePremises` fields. The 27-cell extension remains a separately scoped alternative.
3. Export and independently replay each new analytic/global result at its actual theorem scope. Plan resource budgets from measured export/checker behavior; do not label a partial stream inspection or timed-out checker as acceptance.
4. Preserve the independent W14F record-coverage, W08/W10 reproduction, prior-art, specialist-review, and provider-adequacy obligations in the historical ledger.

## Publication and custody

The original W09 v0.2.1 TeX/PDF packet is in Git and remains 18 pages. The v8 monograph remains 187 pages, deposited v7 unchanged. This continuation is a separate technical report with editable TeX, PDF, receipts, scripts, and a restart checkpoint. No publication deposit or canonical manuscript promotion is implied.

Exact tail, small replay, source-recovery, cleanup, and million-export archives are in [reports/technical/W09-Continuation-2026-12-10/evidence](reports/technical/W09-Continuation-2026-12-10/evidence/). The million ZIP is split into four bounded Git parts; `restore_archive.py` reconstructs and verifies the exact archive. The [connection archive set](reports/technical/W09-Continuation-2026-12-10/evidence-connections/) preserves accepted global/analytic outputs and both failed analytic attempts. The bounded million diagnostic is preserved separately under [million-replay-probe](reports/technical/W09-Continuation-2026-12-10/million-replay-probe/).

[Reports](reports/README.md) · [Continuation checkpoint](reports/technical/W09-Continuation-2026-12-10/CHECKPOINT.md) · [Middle roadmap](reports/technical/W09-Continuation-2026-12-10/MIDDLE-ROADMAP.md) · [Prior ledger](reports/technical/W09-Continuation-2026-12-10/PRE-CONTINUATION-LEDGER.md).
