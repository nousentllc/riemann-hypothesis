# FM-06 sharp-bound resolution and publication review

**Justin Candler / Nous Enterprises LLC — 10 December 2026**  
Internal mathematical, computational and editorial review of the W09 v0.4.0 research package.

## Decision

The previously open mathematical implication for the twelve W09 middle cells now has a complete conventional computer-assisted derivation under the precise Dirichlet nonvanishing hypothesis. The revised manuscript states the resulting sharp conditional generation theorem and its equality case. The new directed numerical certificates, exact interface binding and internal adversarial review support that statement at their described scopes.

Complete formal closure has **not** been obtained. There is still no accepted Lean term from the precise nonvanishing predicate to `FM06.W09.Global.MiddlePremises`. The newly accepted and independently replayed integer certificate and five real finite-sum lemmas are genuine formal additions with narrower statements. They do not silently fill that gap. The package is suitable for external review as a conditional computer-assisted research manuscript; it must not be described as a completely formalized sharp-bound theorem.

The statistical paper remains the previously reviewed 24-page v0.3.0 manuscript, with its complete source and reproduction evidence. The certification companion and synthesis have been revised to v0.4.0 so all three theoretical papers agree on the new classical result and the remaining formal boundary. No new statistical result is asserted by this revision.

## 1. Exact theorem and mathematical scope

Let

\[
U_m=(\mathbb Z/m\mathbb Z)^\times,\qquad
H_y(m)=\langle p\bmod m:p\le y,\ p\text{ prime},\ p\nmid m\rangle,
\]

and let \(G(m)\) be the least integer cutoff \(y\ge2\) for which \(H_y(m)=U_m\). Under the precise hypothesis \(P\), the manuscript proves

\[
G(m)\le c_\star(\log m)^2\quad(m\ge3),\qquad
c_\star=\frac{2}{(\log3)^2}=1.65707089938044608875\ldots,
\]

with equality exactly when \(m=3\). Hence the admissible weak coefficients are \([c_\star,\infty)\); the coefficients giving a strict inequality for every \(m\ge3\) are \((c_\star,\infty)\). The latter set has an infimum and no minimum.

Here \(P\) asserts, for every positive modulus, every complex Dirichlet character and every complex \(s\) with \(\Re s>1/2\), that \(L(s,\chi)\ne0\), except at the principal-character pole at \(s=1\). Using the established analytic continuation, functional equations and induced Euler factors, this is equivalent to the classical ERH zero-location assertion for zeta and primitive Dirichlet completions. The manuscript neither proves this hypothesis nor substitutes an empirical check for it.

The proof joins three ranges: accepted finite generation through \(10^7\); the original twelve fixed middle cells; and the uniform corrected LLS tail for \(\log m\ge58\). The new work is the complete classical middle implication and its numerical certificate. The finite and tail inputs retain their earlier accepted source identities and verification scope.

## 2. What closes the middle argument

The derivation in `analytic/ANALYTIC-CLOSURE.md` and the main paper explicitly supplies the following chain.

1. **A primitive obstruction.** Failure of generation gives a nonprincipal primitive annihilating character whose conductor divides the ambient modulus. The proof includes surjectivity of the reduction on unit groups and preserves the eligible-prime condition.
2. **A separate principal comparison.** The zeta formula includes its pole at one and the correct trivial-zero family. It is not obtained by an invalid principal substitution into the accepted nonprincipal identity. The contour argument supplies the local zero-counting estimate needed to choose good horizontal ordinates.
3. **Complex-character normalization.** The real Hadamard normalization follows from the functional symmetry on the critical line. It does not assume that the zeros of an individual complex character are invariant under conjugation. Multiplicities and the correct normalization factor are preserved.
4. **Reflection and every prime power.** Both reflected derivative signs are derived. The all-prime Euler decomposition includes large primes before the finite relaxation. Its omitted residual is nonpositive, so omitting it gives a valid upper bound. High powers of small primes remain in the exponential contribution even beyond the smoothing cutoff.
5. **A conductor-sensitive budget.** The logarithmic saving applies only to distinct suppressed primes outside the conductor. The divisibility relation proves the required budget. Primes dividing the conductor receive their appropriate unsaved cost.
6. **An unrestricted phase estimate.** The paired all-angle majorant works for both parities and already gives positive margins. The corrected quadratic refinement is retained as an optional improvement and is absent from the main proof's dependency chain.
7. **A uniform cell contradiction.** The argument fixes the real smoothing cutoff and exact smoothing parameter while allowing every modulus in the closed logarithmic cell. A primorial bound controls the number of relevant prime divisors. The finite threshold inequality then contradicts the analytic lower bound for either character parity.

The internal adversarial review identified two domain conditions that needed to be explicit: the real smoothing cutoff must exceed one, and the ambient modulus must be at least two. The final proof derives the first from the certified strict natural-floor relation with a positive floor, and the second from the strictly positive logarithmic cell endpoint, including Lean's convention for the logarithm at zero. No desired middle exclusion is inserted as an assumption into this classical derivation.

## 3. Numerical verification

The exact input CSV retains the original twelve cell endpoints and decimal smoothing strings. Its SHA-256 is `874b12a740fbb773b646bf2009d233d8540f62e3b6fcb98647adbc7fbb5ee329`.

| Check | Executed result | Scope |
|---|---|---|
| Directed integer intervals | All 12 cells and both parities pass | Explicit elementary remainder bounds and integer-directed rounding |
| Complete prime-cost tables | 2,728 rows checked | Every prime below each fixed cutoff is present |
| Smallest even margin | At least 17.114226387959 | Strict certified lower bound |
| Smallest odd margin | At least 4.077466734281 | Strict certified lower bound |
| Independent numerical formulation | Every row and aggregate corroborated at 384-bit Arb precision | Different special-function evaluation route; not an independent human review |
| Exact source binding | All twelve literal accepted fields match | Endpoints, cutoffs, smoothing, complete coverage, primorial and threshold identities |
| Mutation controls | Both rejected | Omitted prime and understated threshold |
| Original phase counterexamples | Four precision/case comparisons pass | Confirms why the unrestricted objective cannot be replaced by the quadratic one |

The principal generator uses standard-library integer and rational arithmetic. The package includes the explicit logarithm, exponential, trigonometric, eta/zeta and digamma remainder arguments. The second numerical route uses direct Arb zeta Taylor coefficients at positive and negative arguments and log-gamma Taylor coefficients. The same manuscript formula is checked through different evaluation paths; this reduces numerical implementation risk but does not independently establish the analytic derivation.

The mathematical identity, interpretation of each interval and the finite computation are separate parts of the proof. The Lean integer gate below verifies the terminal supplied integers, not the entire interval implementation.

## 4. New formal results and actual proof-byte replay

All new compilations used Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The real lemmas used Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The repository's separate current root toolchain is not a substitute for these pins.

### Integer certificate

The root `FM06.W09.IntegerCertificate.allCellsValid` joins twelve cell proofs. Each has six scalar conjuncts: a row count, an exact threshold-sum identity, two strict integer comparisons and two recorded-gap equalities. This is **72 scalar facts**, using the supplied 2,728 cost entries at scale \(10^{12}\).

The fourteen modules compile using ordinary `decide`, with no axiom dependencies. The actual 1,368,017-byte proof export was accepted by stock `leanchecker --from-export` and `con-ron --verified`; the latter checked 192 declarations. Both checkers consumed the same unchanged bytes:

`ff1c37ef03e887ade181d0b606bcb43f89f9158352399397dfd80fc022a41173`.

This gate does not prove prime-list completeness, primality, the transcendental interpretation of an endpoint or applicability of the analytic inequality. Those are deliberately absent from its claim.

### Five real finite-sum lemmas

The source `formal/mathlib/W09ThresholdEnvelope.lean` proves a threshold bound for a bounded-cardinality subset, its pointwise-upper-cost form, the strict-threshold contradiction, the conductor-saving union inequality and their composition. Finite-set inclusion, cardinality, real enclosure, saving and analytic hypotheses remain explicit.

All five roots compiled. Their actual 32,240,156-byte export was accepted by both checkers; verified con-ron checked 7,484 declarations. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. The shared proof hash is:

`99bafd9e687523b3cfb96b3185eee0b46fc3a7a94c34b13f767d4f87f9f002a9`.

The supplement contains both compressed proof streams, the root inventories, exact commands, terminal outputs and unchanged-byte receipts. Compression round trips were checked. Neither accepted result uses `sorry`, `native_decide`, a new axiom or an assumed middle conclusion to manufacture closure.

### Separate million-domain replay

The original 1,332,467,933-byte export was recovered from its four pinned archive parts and checked against the preserved whole-archive and stream hashes. A fresh inventory confirms the intended theorem `FM06.OddScale.B1000000Y167.completeOdd`, with an actual type and proof value, 24,619,215 records and only the standard three axiom declarations. Its SHA-256 is `8cee3b90768ba2d3e32904e2b2177c442416e427620f8fd68d265a8d6b791f1d`.

| Fresh attempt | Time limit | Terminal outcome |
|---|---:|---|
| Bundled verified con-ron, two workers | 1,200 seconds | Timed out; no acceptance verdict |
| Stock Lean `--from-export` | 1,200 seconds | Timed out; no acceptance verdict |
| Pinned source-built verified con-ron, six workers | 1,800 seconds | Timed out; last printed counter was 93,000 of 136,041 declarations |

All three checker processes were reaped after the controlled time limit, and all three after-checks confirmed unchanged proof bytes. The memory guard was not the terminating condition. These are incomplete attempts, not mathematical rejections. Their different counters, implementations and worker settings do not support a controlled speed comparison or a completion-time estimate. The actual receipts and progress logs are preserved, together with the terminal aggregate `replay/million/ATTEMPT-SUMMARY.json`. No checker is left running for a later response.

This older odd-order aggregate is a separate artifact. Its acceptance, if obtained, does not establish replay of the full ten-million-domain finite theorem, the new analytic argument or the global sharp theorem.

## 5. Remaining formal work

The exact outstanding target remains:

```lean
Erdos985.DirichletLNonvanishingRightOfHalf →
  FM06.W09.Global.MiddlePremises
```

To construct it, the formal development still needs the principal comparison and own-character quantitative zero normalization; the reflected Euler and conductor partition argument; proved real enclosures for the numerical functions; the fixed-cell hypotheses and strict contradiction; and twelve field values composed with the accepted global theorem. The written derivations and the five generic finite-sum lemmas now provide a concrete specification and reusable pieces for that implementation. The separate `review/FORMAL-INTEGRATION-MAP.md` identifies the exact existing obstruction, conductor, endpoint, phase, Hadamard and reflection APIs. It also distinguishes the completed-function derivative from the paper's uncompleted logarithmic derivative, and the classical conductor partition from the existing suppressed-prime set. These reduce implementation work without changing the open status of the target.

An integer certificate cannot serve as a proof of its own real-valued interpretation. Likewise, an accepted theorem with `MiddlePremises` as an argument does not establish those premises. The accepted global theorem continues to have its literal two-premise statement until the actual new Lean construction is supplied and checked.

Independent replay of the full ten-million-domain, analytic and global proof closures remains a separate assurance task. External human analytic review has not occurred. These limits do not create an additional assumption in the classical theorem; they describe which verification methods have and have not covered its proof.

## 6. Companion papers, correction notes and publication claims

The W09 manuscript is a full standalone analytic paper. The W14 certification paper and the synthesis now distinguish the completed classical theorem from the earlier accepted formal composition, report the new bounded K/R results, and identify the remaining formal work. Protected scientific content and data were compared with preserved v0.3.0 inputs: 24 W14 assertions and 25 synthesis assertions pass. Their new PDFs each contain 31 pages, with resolved references and inspected changed pages.

The statistical manuscript remains the 24-page, scientifically reviewed v0.3.0 edition. Its census, transport, overlap and reproduction findings are preserved. The prior review established exact reproduction at the recorded scopes and corrected the interpretation of character–modulus incidences, shared support and post-outcome diagnostics. This revision introduces no new prospective experiment, claim of independent statistical replication or stronger generalization claim. Its entire reviewed reproduction package accompanies the new theoretical work.

The recovered exporter evidence, Miller derivation review, source-priority assessment and correction-note relationships from the prior scientific/editorial review remain preserved in the supplement. The short notes function as correction and provenance records supporting the expanded papers. They are not promoted to additional independently established theorems or used to duplicate the main result. No new historical priority claim is added to the sharp-bound manuscript.

The final publication label must match the claim actually supported: **conditional computer-assisted sharp-bound proof, with specified partial formal verification**. A claim of complete Lean formalization or complete independent replay would be premature. The title, abstract, theorem, evidence appendix and companion status statements now follow that distinction.

## 7. Reproduction and preservation

The final supplement includes manuscript sources, final PDFs, complete directed certificates and algorithms, mathematical review, portable exact-input bindings, new Lean sources and proof exports, selected accepted source/readback evidence, original statistical reproduction materials and correction-note evidence. The main README separates elementary numerical checks, optional Arb checks, Lean compilation, proof replay and manuscript builds.

The binding scripts now use `accepted-inputs/w09/evidence` inside the bundle; they were also run successfully from a different working directory. All 34 preserved evidence files retain their original bytes, and the original 21-entry source provenance record verifies. Temporary runtime paths in historical execution receipts describe that execution and are not hidden dependencies of the portable checks. The large historical million-domain stream and third-party toolchains are recovered from pinned external archives rather than duplicated.

Review hypotheses were tested directly: a shared analytic error was addressed by a separate derivation and adversarial reading; fragile numerical positivity was addressed by directed bounds, complete cost tables, mutation controls and a different numerical evaluation route; an apparent closure caused by an unfilled formal argument was addressed by inspecting the actual theorem interfaces and stating the missing constructor explicitly. The third remains an actual formal implementation gap. This review makes no numerical probability claim about GRH or about proof correctness.

No remote publication is implied by this document. Repository and distribution actions, if performed, are recorded separately from the mathematical verification receipts.
