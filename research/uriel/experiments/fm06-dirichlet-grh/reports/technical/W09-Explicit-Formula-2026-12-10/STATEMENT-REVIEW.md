# W09 negative-shift statement review

Review date: 10 December 2026. Scope: five core modules and seven follow-on modules, containing 32 named theorem roots and six definitions.

## Finding and evidence boundary

**No mathematical contract mismatch was found.** The formulas preserve the exact smoothing weight, real cutoff, original character's zero multiplicities, full gamma head, and explicit assumptions. The final character formulas introduce no extra convergence premise. The remaining limitations concern the proven parameter range, theorem packaging, and the analytic work downstream of the explicit formula.

All twelve reviewed modules match the source bytes in accepted hosted run **48651132405**, source commit **`a3ace2f50ba430066ed5b2bd4b496c9091eb10ea`**. Its actual `W09ContinuationAudit.log` prints all 32 theorem types and reports only `propext`, `Classical.choice`, and `Quot.sound` for every root. The review checked every source against the artifact and verdict, all twelve object hashes and successful compiler exits, the complete module/root inventories, and all 80 artifact manifest entries. The five core sources also match the earlier accepted eleven-root run **48649456569**, source commit **`2b513144fd62eaa8014e0e525b971b55922c0caa`**. Matching successful local compilation receipts remain recorded separately as development evidence.

This review did not run Lean, change sibling source files, or perform an independent proof replay. The reviewer authored the family module and the two gamma follow-on modules, so those three received self-review; the remaining nine modules received peer review. Historical “uncompiled” comments in candidate files do not override later compilation receipts, and local compilation does not replace the final named-root audit. This review supersedes the earlier candidate-status descriptions in `MIDDLE-INTERFACE-REVIEW.md` for these analytic modules; that document's missing-interface analysis remains applicable.

## Exact assumptions and formulas

The final paired and unpaired character formulas have the same assumptions:

- `N : ℕ` with `[NeZero N]`;
- `χ : DirichletCharacter ℂ N`, `χ.IsPrimitive`, and `χ ≠ 1`;
- real `x ≥ 1` and real `0 < a < 1/2`;
- `hGRH : Erdos985.DirichletLNonvanishingRightOfHalf`.

The last assumption is the exact accepted proposition

```lean
∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
  1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) →
    DirichletCharacter.LFunction χ s ≠ 0
```

No source in the packet supplies a proof of that proposition. The unconditional gamma and negative-strip factorization results do not take it as a hypothesis.

Write \(F_\chi=\operatorname{completedLFunction}\chi\), let \(\rho\) range over the subtype of zeros of that same function, and put \(m_\rho=\operatorname{analyticOrderNatAt}(F_\chi,\rho)\). Set \(\kappa=\operatorname{parity}\chi\in\{0,1\}\), \(m_k=2k+\kappa\), and \(H_\chi(s)=L'_\chi(s)/L_\chi(s)\). Here \(H'_\chi\) means the complex derivative in \(s\), evaluated at the indicated point; it is not differentiation with respect to \(a\).

The finite weighted sum is

\[
S_\chi(x,a)=\sum_{0\le n\le\lfloor x\rfloor}
 \Lambda(n)\chi(n)\left(\frac n x\right)^a\log\left(\frac x n\right).
\]

The finite ratio power is explicitly a **real power**, cast into \(\mathbb C\). The proof converts it to complex powers using nonnegative bases and \(x>0\). It does not assume a general branch-insensitive law for complex powers.

The accepted paired residue is

\[
R_x(w)=\frac{x^w}{w^2}-\frac{\log x}{w}
       -\frac1{w^2}-\frac{\log x}{2-w}.
\]

The accepted normalized paired statement is exactly

\[
S_\chi(x,a)=x^{-a}\left[
 -\sum_\rho m_\rho R_x(\rho+a)
 -\sum_{k\ge0}R_x(a-m_k)
 -H_\chi(2-a)\log x\right].
\]

The accepted normalized unpaired statement is exactly

\[
S_\chi(x,a)
 =-\sum_\rho m_\rho\frac{x^\rho}{(\rho+a)^2}
  -\sum_{k\ge0}\frac{x^{-m_k}}{(a-m_k)^2}
  -x^{-a}\left[H_\chi(-a)\log x+H'_\chi(-a)\right].
\]

Its conclusion also states `Summable` for both powered families. The sign of each sum, the \(\rho+a\) and \(a-m_k\) denominators, the exponents after normalization, and the scalar on the logarithmic-derivative terms agree with the intended negative-shift formula.

## Contract checks

| Check | Finding | Evidence and implication |
| --- | --- | --- |
| Extra analytic premise | None added to final character identities | Generic real Perron assumes coefficient summability, but `shifted_identity_negative` proves it using the accepted twisted von Mangoldt L-series theorem at real part \(2-a>1\). |
| Original character | Preserved | Every zero family and the direct negative-point \(D\) derivative uses zeros of `completedLFunction χ`, with `analyticOrderNatAt` of the same function. There is no inverse-character substitution, simple-zero assumption, or finite zero truncation. |
| Sum/integral interchange | Explicitly justified | `zeroFamily` and `gammaFamily` each return term integrability, summability of integral norms, residue summability, and the integral–sum equality. |
| Gamma head | Preserved | All final gamma sums range over every `k : ℕ`, including zero. Tail proofs restore the head using the natural-index shift identities before asserting full sums. |
| Negative-point quotients | Nonvanishing proved | The factorization establishes gamma-factor and L-function nonvanishing on \(-1<\Re s<0\). Completed-L nonvanishing there follows from the accepted unconditional primitive nonprincipal open-strip zero theorem. |
| Differentiation | Local equality available | The assembly transfers derivatives from \(D-G\) using equality throughout a neighborhood of \(-a\), not just equality at that point. |
| Real cutoff | Preserved | The formula uses `range (Nat.floor x + 1)` with arbitrary real \(x\); the weight eliminates the zero and integral endpoint terms. |
| Summability packaging | One documented API caveat | The normalized paired root states only its equality. Its immediately preceding paired root supplies both family summabilities under identical hypotheses. The normalized unpaired root includes both summability conclusions directly. |

For the gamma head, the powered family has

\[
\Gamma_{x,a,0}=\begin{cases}
 1/a^2,&\kappa=0,\\
 x^{-1}/(1-a)^2,&\kappa=1.
\end{cases}
\]

These are terms of the asserted full series, not an omitted error. The gamma derivative proof obtains the tail from the positive point \(2-a\), applies the recurrence on a neighborhood, and restores this finite head. The gamma difference series has the full statement

\[
\operatorname{HasSum}\left(k\mapsto
 \frac1{2+m_k}-\frac1{-a+m_k}\right)
 \bigl(G_\chi(-a)-G_\chi(2)\bigr),
\]

with no extra summability hypothesis. Its proof subtracts two accepted positive-point expansions, restores the head, and applies the recurrence at both anchors.

The direct own-character derivative gives

\[
H'_\chi(-a)=
 -\sum_\rho\frac{m_\rho}{(-a-\rho)^2}
 -\sum_{k\ge0}\frac1{(-a+m_k)^2}.
\]

The zero denominator equals \((\rho+a)^2\). This direct route avoids the reindexing gap that would remain if a functional-equation transport produced only the inverse-character zero sum.

### Cutoff and domain qualifications

The Lean sum ranges from zero to \(\lfloor x\rfloor\). Its zero term vanishes; in the character sum, \(\Lambda(0)=0\) also supplies that fact. When \(x\) is an integer, the upper term has \(\log(x/x)=0\). Consequently the weighted sum agrees mathematically with the strict convention \(1\le n<x\); no half endpoint contribution remains. The formulas do not round \(x\) to \(y\) or replace it by \(y+1\). A separate adapter to any differently encoded strict-cutoff definition is still a downstream interface task, not one of these 32 roots.

The proven range is **\(0<a<1/2\)**. This covers all twelve controlling smoothing input strings, including the longer exact decimal strings, but does not formalize the paper's full \(0<a<1\) range. The real-cutoff assumption \(x\ge1\) includes the intended \(x>1\) domain and the harmless endpoint \(x=1\). The theorem is restricted to primitive nonprincipal characters; substituting the principal character would violate an explicit hypothesis.

## Adversarial interpretations checked

| Hypothesis | Result |
| --- | --- |
| H1: apparent completion was obtained by adding an unresolved convergence or nonvanishing premise | Not supported by the inspected statements. The final parameter lists contain only the stated GRH, character, and domain assumptions. Intermediate generic hypotheses are discharged in composition. |
| H2: normalization changed the weight, character, cutoff, derivative sign, or finite gamma head | No such discrepancy found. Exact definition bodies and accepted elaborated readbacks for all 32 roots agree with the displayed formulas. |
| H3: the exact formula is an established intermediate result, while numerical middle exclusions remain open | Supported. None of the 32 accepted roots constructs a middle-cell exclusion or a quantitative reflected error bound. |

These are bounded review findings. Source, object, manifest, and readback matches are mechanical checks, and the terminal 32-root gate supplies the named-root acceptance evidence. Neither that gate nor this statement review constitutes independent proof-byte replay.

## Claims this packet does not establish

The unpaired identity still contains \(H_\chi(-a)\) and \(H'_\chi(-a)\). Reflection to \(1+a\), conductor-dependent inequalities, and the cell-specific constants remain downstream. The absence of an explicit \(\log N\) in the unreflected identity is expected: the conductor contribution remains encoded in the logarithmic derivative until reflection is performed.

`pairDomination` supplies an existential nonnegative constant sufficient for convergence. It does not supply the explicit numerical error bound required by a cell certificate. Likewise, exact summability and algebraic unpairing do not establish the principal/zeta comparison, the eligible-prime prime-power defect, or the analytic substitution into the accepted conductor log budget.

All twelve exact `MiddlePremises` fields remain unfilled. The precise cell triples and remaining implication chain are documented in `analytic-family/MIDDLE-INTERFACE-REVIEW.md`. The separate 27-cell study, finite assembly, `LLSOutside`, `TailArithmetic`, final global equality/strictness, and million-domain independent replay receive no new acceptance claim from this statement review. The accepted combined verdict records independent replay as `NOT_RUN`.

## Source inventory

Hashes below identify the source bytes reviewed and accepted in the combined hosted gate. All five core hashes also match the earlier core gate. Proof edits after this snapshot require refreshed compilation and audit evidence even when statements remain unchanged.

| Module | Group | Roots | SHA256 |
| --- | --- | ---: | --- |
| `W09NegativeShiftEstimates` | Accepted core | 3 | `f1585ea067bacf3842fc1c0d2d3e257ddb838463592cc9d754b2b72e3f779d29` |
| `W09RealPerron` | Accepted core | 3 | `ac3df49546e12abf9932c6399a0700c017dcf0b9aa2e93ee1ba5f76ac3e4fc62` |
| `W09NegativeShiftFamilies` | Accepted core | 2 | `de40655380ffc8121d48115434d0c086d1e4ccb999c0a4d4ebb6b3fca01baee4` |
| `W09NegativeShiftIdentity` | Accepted core | 2 | `c013fff56dd59ff99e08dc634eba34816ed466b70ce1b79146b4d4c2b8485584` |
| `W09NormalizedNegativeShift` | Accepted core | 1 | `4c714598b196dad22d4cb1258c59c93f5d61b9f86a8c3bda4a361250ec113b67` |
| `W09NegativeLogDerivative` | Accepted follow-on | 10 | `eccb8b05b7d4302dcbc6da12aca3f5d6812f44a3009c3f9fe4f6bdb3c89786c0` |
| `W09NegativeZeroDerivative` | Accepted follow-on | 2 | `d3557f48de8117dbf3e51cab5b4a8797c74ba012ede5fe9aa2804616b7859d64` |
| `W09NegativeGammaDerivative` | Accepted follow-on | 3 | `cfb14a8f0abad9ae697dee09ad853a5a5ea6385d81e426f8303b06030425c2e2` |
| `W09NegativeDerivativeAssembly` | Accepted follow-on | 2 | `f4f14383a2229c437a32b9d1e0940cbf930a47fb4f3d00aeaf916fdc40ed9dca` |
| `W09NegativeGammaSeries` | Accepted follow-on | 2 | `1eff94610acc4ec399591fc26e56c739a43e7788e39e4f0ef1d41d00b7fc8900` |
| `W09NegativeUnpairedIdentity` | Accepted follow-on | 1 | `a9ab70087f4dfc96812ba7ff71990af402f28ebf86c0234e13e3fcd0dbc70109` |
| `W09NormalizedUnpairedIdentity` | Accepted follow-on | 1 | `55703f283d3afd3c276f42d720f9a14be3ee83cd184c57538d181a8008245ecd` |

The companion `STATEMENT-REVIEW.json` records each path, source hash, imports, complete declaration headers and definition bodies, matching local success receipts, and actual elaborated readbacks for all 32 roots. Its contract fingerprint includes imports and lexical namespace/open/variable context, removes comments, collapses whitespace, and excludes theorem proof bodies. It is a **source fingerprint**, not an elaborated Lean type hash; unused ambient variables do not automatically become theorem parameters. This distinction prevents proof-only changes from being mistaken for statement changes without treating unchanged fingerprints as acceptance of new proof bytes.

## Evidence references

All paths are relative to the continuation workspace root `w09-next-20261210/`.

- Accepted combined theorem types and axioms: `evidence/analytic/accepted-48651132405/artifact/W09ContinuationAudit.log`.
- Earlier accepted core readbacks: `evidence/analytic/accepted-48649456569/artifact/W09ContinuationAudit.log`.
- Accepted combined source/object matches and status: `evidence/analytic/accepted-48651132405/artifact/` contains `verdict.json`, `protocol.json`, and `SHA256SUMS`.
- Environment: the combined artifact's `lean-version.log` and `environment-identity.json`; Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- Exact external proposition: `accepted/analytic/sources/Erdos985/Statement.lean`.
- Parity and gamma normalization: `accepted/analytic/sources/Erdos985/Analytic/ExplicitFormula/Basic.lean`.
- Accepted paired-residue definition: `accepted/analytic/sources/LLS/L1/ShiftAux/Identity.lean`.
- Exact middle interface: `accepted/analytic/sources/W09GlobalEnvelope.lean` and the separate middle-interface review.
