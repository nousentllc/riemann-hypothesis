# Lean Verification Results — recovered continuation

Recovery date: 10 December 2026, America/Detroit. Source branch: `experiments/fm06-w07-formal-closure`; inspected predecessor: `b915a5bdef1d00e1379867323b5aa511c550226c`.

## Last accepted state

The supplied crashed-chat checkpoint was accurate when the 100-batch assembly was still running. It is now superseded by the terminal evidence below.

| Gate | Result | Exact evidence |
| --- | --- | --- |
| Corrected W09 paper | PDF and TeX build entry point present; 29 packet blob identities and sizes match the preserved comparison | [Fresh custody check](W09-PAPER-RECOVERY-VERIFICATION.json) |
| Wave A | Closed repair, validation and original 100-batch custody objectives retained | [Original Wave A evidence](../Wave-A-2026-12-10/README.md) |
| Wave B interface | K accepted, OddPremise → FinitePremise | [Run 48514539182](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48514539182) |
| Wave B full100 | Complete 10M completeOdd and actual FinitePremise K accepted, 05:08:47 EST | [Acceptance receipt](full100/FULL100-ACCEPTANCE.json), [run 48514539474](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48514539474) |
| Wave B workflow cleanup | Failed ordinary unmount: target busy, exit 32; successful science and artifact upload retained | [Full100 results](full100/RESULTS.md) |
| Wave C preparation | Numerical replication and 30 elementary endpoint/coverage roots accepted; failed predecessor retained | [Run 48516702825](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48516702825), [hosted receipt](../W09-27-Cell-Replication-v0.1.0/hosted-accepted-48516702825/HOSTED-ACCEPTANCE.json) |
| Earlier 1M independent replay | Cancelled during stock leanchecker after export; no R verdict | [Run 48485977874](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48485977874), [replay status](MILLION-REPLAY-STATUS.json) |

## Mathematical continuation

The accepted `FM06.WaveB.globalSharpFromFinite` takes `MiddlePremises`, `LLSOutside` and `TailArithmetic` as explicit arguments. It has no remaining FinitePremise or OddPremise argument. Its type returns the original `SharpWitness`, including strictness for moduli greater than three, conditional on those analytic inputs.

1. Connect accepted `tailQGe3000` and `uniformLLSTail` to the exact `TailArithmetic` interface. Source inspection suggests a small definitional adapter; no such adapter has been compiled or accepted in this recovery.
2. Establish the middle-region implication through generation failure, an annihilating primitive prime-order character, the explicit formula, conductor saving and the numerical contradiction. The current global route still uses twelve cells. The accepted 27-cell preparation does not supply this implication.
3. Retain the precise external GRH-based `LLSOutside` input or formally derive it at the intended dependency identity.
4. Assemble the final supported equality/optimality statements with the separately accepted coefficient lower bound and export the actual complete endpoint dependency cone for independent replay. Preserve weak equality at modulus three and strictness above three.

The complete finite domain is 3 ≤ n ≤ 10,000,000. This does not upgrade the separate 100-billion numerical record census to formal acceptance. The new 744,955-byte result ZIP contains compiled output modules and receipts, not all 89,461,723,864 logical import bytes or an independently replayed proof stream.

## Operational continuation

The full100 source is `0fe9efe233b55ebd4b80b565fd34074abd56cda9`; run 48514539474/job 149041060718. Its workflow triggers a new full assembly when its own file is changed on the research branch. The recovered study has not been rerun. Diagnose the busy mount and test a bounded cleanup repair on an isolated branch before another production execution; preserve the original failure.

The cancelled 1M replay exported 1,332,467,933 bytes / 24,619,215 records with SHA-256 `8cee3b90768ba2d3e32904e2b2177c442416e427620f8fd68d265a8d6b791f1d`. Its 180-minute job limit is consistent with the cancellation timing but is not a confirmed trigger. No stock leanchecker or con-ron success is established for that attempt. Do not resume from a presumed replay pass.

This recovery verified live GitHub terminal metadata, original artifact digests, ZIP integrity, manifest entries, named proof verdicts, source identities and the existing paper packet. It did not perform a new Lean compilation or claim independent scientific validation. Original report editions, proof statements, failed attempts and the frozen study protocols retain their identities.
