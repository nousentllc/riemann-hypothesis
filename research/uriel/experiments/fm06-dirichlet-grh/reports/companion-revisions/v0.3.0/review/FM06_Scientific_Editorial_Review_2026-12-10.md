# FM-06 companion manuscripts: scientific and editorial review

**Date:** 10 December 2026  
**Disposition:** completed internal revision and reproduction pass; working manuscripts for author review  
**Accepted research cutoff:** `c5ae4447953ae134066a84fc8ae36ff696061cf8`  
**Public specialist-note/evidence cutoff:** `066f7c5169447f0677c83c1c94360ca1e709a952`

## 1. What this revision accomplishes

All three requested workstreams have been carried into actual manuscript revisions. The analytic and certification papers now agree on the accepted finite scope and remaining analytic hypotheses. The statistical paper has a completed internal scientific/editorial review, reproduced numerical outputs, exact-rational checks and additional diagnostics. The short specialist notes have explicit relationships to the larger papers, the omitted exporter experiment has been recovered, and the Miller derivation and priority wording have been reviewed. The synthesis incorporates those reconciled conclusions.

The four principal manuscripts contain **109 pages**: W09 analytic, 25; W14 certification, 30; W08/W10 statistics, 24; synthesis, 30. These are substantive revisions of the prior 18-, 26-, 20- and 30-page manuscripts. Additional length comes from explicit mathematical hypotheses, accepted results, reproducible methods and limitations. Page count is not used as evidence of scientific completeness.

The associated short-note working revisions are included in the source package: Miller, 10 pages; binder/exporter fidelity, 8 pages. They are marked v1.1.0-review and do not claim that their earlier DOI identifies the revised file. The four longer manuscripts are v0.3.0 working revisions. No new Zenodo publication or remote Git promotion was performed as part of this revision pass.

## 2. Analytic manuscript: what is accepted and what remains open

The revised W09 paper, *A Candidate Sharp Conditional Bound for Prime Generation of Multiplicative Groups*, integrates the actual accepted sufficient finite input through **10,000,000**, the uniform LLS tail and the accepted global composition. The old statement that the finite input remained open was stale. “Full100” identifies **100 production batches**, not a hundred-billion proof. The full finite certificate's scientific gate passed; the historical workflow's later cleanup failure remains separately documented.

The accepted nonprincipal explicit formula is stated with its actual domain: primitive nonprincipal character of nonzero conductor, real cutoff **x ≥ 1**, smoothing **0 < a < 1/2**, and the precise Dirichlet nonvanishing proposition. It includes both summability conclusions, original-character zero multiplicities, the full gamma family and the complex argument derivative at −a. The even gamma head is 1/a²; the odd head is x⁻¹/(1−a)². Neither can be silently omitted. The nonprincipal theorem cannot be turned into a principal/zeta comparison by substituting the excluded principal character.

The global composition supplies actual finite and tail inputs and retains exactly two proposition arguments:

1. **`MiddlePremises`: all twelve original middle-range generation exclusions.**
2. **`DirichletLNonvanishingRightOfHalf`: the precise analytic nonvanishing hypothesis.**

Every one of the twelve middle fields remains open. Their literal types quantify a natural modulus and the two inequalities placing its logarithm in a specified closed interval; they conclude that generation does not fail at the fixed natural cutoff. Character assumptions and analytic estimates belong to the proposed construction of those fields, not to the fields' direct arguments.

The accepted equality result concerns a supplied generating witness. The least-cutoff function G is introduced classically in the manuscript, and its conclusion follows by minimality and G(3)=2. That classical corollary is explicitly distinguished from the literal Lean export. The separate 27-cell numerical/endpoint study does not fill the controlling twelve-field structure.

The revised paper preserves the v0.2.1 phase correction. For an odd-parity prime-order character, order two restricts its actual phases to 0 and π. The resulting two-phase maximum bounds that character's actual contribution. It is generally a lower bound for the unrestricted angular supremum, so the former all-angle upper-bound claim was false. The paired all-angle majorant remains available independently of the optional quadratic refinement.

The current uniform tail gives the exact rational comparison

`B(m)/log(m) ≤ 477250699/1682000000 < 0.284` for `log(m) ≥ 58`.

Its readable derivation and accepted source are included. The earlier 336-cell and far-tail calculations remain complementary historical checks.

**Review judgment:** the manuscript is now a coherent account of the accepted conditional state. It must not be described as a completed sharp theorem under GRH alone. Stronger closure requires the principal comparison, quantitative reflected estimates, prime-power defect and conductor/prime-budget substitutions to yield all twelve uniform contradictions. The working paper can be evaluated on its explicitly conditional scope; completion of those contradictions is additional mathematics.

## 3. Certification manuscript: separate the three finite objectives

The W14 paper, *From Enumeration to Certification*, now distinguishes:

| Objective | Current status |
|---|---|
| Sufficient sharp-bound generating cutoffs through ten million | Accepted finite input at K level |
| Exact strict-record reference through modulus 63 | Accepted bounded formal envelope |
| Twenty-four strict records through one hundred billion, maximum 167 | Historical numerical census; complete large-domain K/R record certificate remains open |

K denotes accepted stock Lean compilation plus exact statement and axiom audits. R additionally requires the same serialized proof bytes to be accepted by an independent checker implementation. A standard axiom inventory does not discharge explicit proposition arguments. This revision integrates existing accepted K/R evidence; it does not claim fresh Lean compilation or independent proof-byte replay.

The main exposition now develops the mathematical contracts: primitive cost, local power coordinates, inverse/annihilator witnesses, omission completeness, verified arithmetic and interval composition. Long identifiers and receipt inventories are placed in appendices or the evidence package. The actual finite adapter and its odd/quadratic/small-band inputs are read back against the accepted source.

The unchanged C++ stress implementation was rerun. It reproduces **82,020** odd-order/cutoff classifications through modulus 20,000, including **117** deficiencies at cutoff 13 and no deficiencies at cutoff 139. It also reproduces direct generation for **22,899** small-band moduli and rejects both retained witness-corruption controls. This is an internal rerun of a retained implementation; its two arithmetic formulations are a bounded cross-check, not external replication.

The incomplete Stage B2 matched benchmark remains incomplete. All six selected data compilations and all **18 optimized trials** passed; **10 of 18 reference trials** completed, and eight timed out. The revised text preserves those censored outcomes. It does not calculate an ordinary median from successful reference trials alone, infer a broad speedup, or promote the full prespecified matched benchmark to a pass.

**Review judgment:** the finite result and certifying architecture are sufficiently concrete for substantive review. The missing hundred-billion strict-record certificate is a limitation of that larger objective, not a reason to continue labeling the ten-million sufficient input as open.

## 4. Statistical manuscript: reproduction and consequential interpretation changes

The statistical paper, *Beyond Random Generation*, now reports its estimands consistently. Model predictions sum **character/modulus incidences**. Counts of primitive quadratic characters use **signed fundamental discriminants**. Distinct numerical conductors and distinct obstructed moduli are separate projections and must not be interchanged.

The full retained census/reproduction workflow passed, including the original domains through two billion, the prefix-only and outcome passes through three billion, alternate wheel configurations and the archived prediction calculations. Original frozen input/evidence files were preserved. The current execution is retrospective. Recorded hashes establish content identity, but do not independently establish the historical order in which predictions and outcomes were generated. The manuscript therefore describes the original freeze as author-recorded.

The additional review checked **1,212** decomposition input rows, **60** domain/prime-step transitions, **195** exact mixture identities and **16** exact-rational model/endpoint predictions. The largest difference from archived binary64 accumulation was approximately **1.2841×10⁻⁶**, below the precision of every printed prediction. A separately implemented direct census through **one million** agrees with the corresponding C++ counts. The historical full M0 rank-null census remains archived-only and is not misrepresented as rerun here.

### Shared support changes the interpretation

The follow-up interval `(2×10⁹, 3×10⁹]` contains:

- **455,389 primitive characters**, represented by signed discriminants;
- **455,351 distinct absolute conductor values**;
- **1,622,623 prefix character/modulus incidences**.

Thirty-eight numerical conductor values carry both signs. Historical machine columns named “conductors” are retained for reproducibility and explicitly interpreted as character counts when that is what their data represent.

Of the follow-up support, **271,562 characters (59.633%)** also occur in the historical union **[3, 2×10⁹]**, used for the expanded refit. This overlap figure is not the overlap with the original small training interval [3, 10⁸] alone. They account for **1,438,796 incidences (88.671%)**. The disjoint modulus intervals therefore reuse many of the same character signs. This is a transport experiment across modulus domains with changing incidence weights and a mixture of previous and new characters; it does not supply independent character populations. This limitation does not invalidate the observed finite counts, but it materially narrows the interpretation of predictive generalization.

### Primary endpoint and exploratory diagnostic

At cutoff 97, the observed incidence count is **394**. The pooled refit predicts **317.7929**, and the magnitude-stratified M3 model predicts **366.4485**, reducing absolute count error by approximately **63.85%**. M3 improves the aggregate prediction at all four archived endpoints while continuing to underpredict each. Those cutoffs are nested survivor endpoints, not four independent tests.

The new post-outcome origin diagnostic gives:

| Character origin | Observed incidences | Pooled prediction | M3 prediction |
|---|---:|---:|---:|
| Present in earlier support | 278 | 284.6312 | 284.1982 |
| Absent from earlier support | 116 | 33.1617 | 82.2503 |

The primary improvement is concentrated in previously absent characters. This is explicitly exploratory and was not an archived frozen endpoint. It is not a causal explanation or evidence of improvement in every subgroup; at cutoff 67, M3 is slightly worse in the previously present subgroup. Incidence subgroup counts add, while projected distinct-modulus counts can overlap.

**Review judgment:** the descriptive finite-population and prediction findings reproduce. The corrected paper has a stronger methodological account, including a consequential limitation and a useful design implication. A future confirmatory test must specify whether it evaluates reused characters, new characters or their mixture. Another later modulus interval alone is insufficient to claim independent support.

## 5. Specialist notes, recovered evidence and priority

The three short notes cover distinct contributions. They are now mapped as antecedents or methods studies rather than treated as substitutes for the longer companion series.

| Existing specialist publication | Relationship to the longer work |
|---|---|
| Record-generating bounds — DOI 10.5281/zenodo.25071866 | Computational record result and inverse-cost lineage used by W14 and the synthesis |
| Exact Miller cutoffs — DOI 10.5281/zenodo.25071897 | Exact-arithmetic subroutine and antecedent primality application; separate from W09's sharp generation argument |
| Binder-annotation fidelity — DOI 10.5281/zenodo.25071983 | Proof-serialization methods supporting W14's inventory and replay discipline |

### Exporter evidence recovered

All **77 original files**, totaling **7,393,318 bytes**, were recovered from the pinned public Git tree. Every recovered Git blob identity matches. The original auditor reconciles **26 archived runs**, **18 distinct stream digests**, **20 submitted baseline hashes** and **52 archived checker verdicts**: 26 stock Lean and 26 verified con-ron. It produces **zero fresh kernel verdicts** in the executed default mode.

The four-way ablation is now inspectable from its original streams and field comparisons. The three stock mismatch counts are 11, 97 and 152. Metadata-only changes leave them unchanged; index-only changes give zero, one and one; the joint patch gives zero in all three. The common index-only residual is `Bool.noConfusionType.value`.

A new bounded inventory check validates specified requested subsets of six demo roots, their type/value requirements, referenced expressions and uniqueness across **18 demo export files**, for **96 requested field instances**. These 18 files are not the same counting object as the 18 distinct digests across all 26 runs. All four omission/duplication controls reject. The expected inventory is archival; this does not prove arbitrary dependency-closure completeness, fresh environment equality or a general exporter-correctness theorem.

The binder working revision removes the previous evidence-omission claim and includes the new bounded inventory result. Its original performance observations remain historical; no new full-Mathlib benchmark is asserted.

### Miller derivation and priority

The derivation was checked against Nesterenko and Waldschmidt's original Theorem 1, including the literal coefficient **211**, algebraic degree and height bounds, parameter choices, the rounded separation constant **350000**, the fixed-point enclosure width and the precision cap. A second internal mathematical review identified no correction to the examined derivation. The stated schoolbook cutoff complexity remains **O(b³ log³ b)** time and **O(b log b)** working bits under the specified algorithm. These are conservative upper bounds, not optimality or practical-performance claims.

The numerical audit reproduces all **7,854** archived exact boundary cutoffs, **224** generated large-input cases through 8,192 bits and **390** exact-rational enclosure checks. Current Linux floating results show 457 underestimates and 1,270 overestimates, versus 1,269 overestimates in the historical macOS run; exact integer cutoffs agree. No decision changes or oracle disagreements occur in the selected corpus.

The contribution statement now credits earlier use of transcendence bounds for exact rounding. Lefèvre, Muller and Tisserand (1997) explicitly discuss such a Nesterenko–Waldschmidt application. The defensible contribution is the worked uniform specialization to this composite cutoff, its enclosure algorithm and boundary audit. The search does not establish exhaustive priority for that specialization. A conservative integer cutoff already suffices for the conditional primality application, so exact-floor computation is an interface choice rather than a prerequisite for correctness.

Primary sources for this review:

- Nesterenko–Waldschmidt: https://arxiv.org/html/math/0002047v1
- Lefèvre–Muller–Tisserand: https://www.vinc17.net/research/papers/arith13.pdf
- Brent's elementary-function work: https://maths-people.anu.edu.au/~brent/pub/pub034.html
- MPFR 4.2.2 manual: https://www.mpfr.org/mpfr-4.2.2/mpfr.html

## 6. Publication disposition and remaining work

The current deliverable is a coherent **internal review edition**, with source-level claims reconciled, bounded numerical reproduction completed, and rendered PDFs inspected. It is not an external referee report or an independent laboratory replication.

The certification and statistical papers now have defensible, explicitly scoped results for author and specialist review. The analytic paper should retain its candidate/conditional framing until the twelve original middle implications are proved. The synthesis should describe that exact state. The short notes remain separately scoped publications, with the two working revisions available for a later versioning decision.

The remaining substantive tasks are specific:

1. Construct all twelve original middle exclusions from the precise analytic hypothesis and accepted formula, including the principal and quantitative inequality bridges.
2. Independently replay the appropriate new proof bytes if stronger R-level assurance is desired; the incomplete million-domain replay and older two-root replay cannot be promoted to the expanded analytic/global packet.
3. Execute a newly frozen statistical test whose population design handles character reuse explicitly. The current exploratory subgroup diagnostic can inform that design, but cannot retrospectively become its confirmatory endpoint.

One requested legacy check was not rerun: the original python-flint/Arb phase script at its two archived precisions. The dependency was unavailable in the environment. Its archived evidence remains preserved, the corrected mathematics was reviewed, and the separate twelve-cell elementary interval reconstruction reproduced. This limitation is disclosed in W09's review and verification receipt.

No scientific result is promoted merely because its manuscript is longer, its code finishes, its hashes match, or its axiom list is short. The accompanying claim ledgers preserve the domain, assumptions, evidence tier and unresolved obligations needed to interpret each conclusion.
