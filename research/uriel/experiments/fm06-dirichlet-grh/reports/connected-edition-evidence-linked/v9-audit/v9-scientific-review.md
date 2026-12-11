# FM-06 v9 scientific review

11 December 2026. Review of candidate Git blob `4e5be0920395e46fee4e897e4ff5530f9a3143e9` at `e98b9ec70bbb07a79204a8fbe1c8a5ecaff349da`, against the accepted continuation and independent primary-source reads. This is a separate same-model review context, not external human peer review. No Lean source was modified, no full-domain sweep was repeated, and no new proof checker ran.

## Verdict

The proposed continuation is materially consistent with its pinned evidence. No substantive new mathematical contradiction was found in the scoped claims. The release should make three clarifications below and preserve the explicit claim boundaries. The fresh 24-point exact threshold check and recovered historical exporter receipt audit strengthen the release evidence without changing the global proof status.

## Required or advisable manuscript clarifications

### 1. Exact-record domain is modulus 63

The phrase “The reference proof of exact strict records reaches 63” is ambiguous. Replace it with:

```tex
The reference proof certifies the exact strict-record set for moduli
$3\le n\le63$, with both upper and lower witnesses.
```

The accepted six record pairs are `(3,2), (4,3), (6,5), (12,7), (20,11), (24,13)`. This is not a theorem reaching generating cutoff 63. Primary evidence: [W14 formal audit](https://github.com/nousentllc/riemann-hypothesis/blob/1a2b2fe140bf048f10356b7ec5541e13da491158/research/uriel/experiments/fm06-dirichlet-grh/reports/companion-revisions/v0.3.1/w14/formal/W14-FORMAL-AUDIT.md).

### 2. Attribute the known exporter remedy at its historical presentation

Insert after the opening paragraph of the section labelled `sec:exporter-fidelity`, before “A comparison against the compiled environment”:

```tex
The serialization problem and structural-key remedy predate this
evaluation. The standalone exporter issue opened by \code{ascrivener}
on 24 October 2026 identifies the expression-index collision. The
subsequently revised patch by \code{JoAdo07}, with
\code{nyapicom}'s analysis of the metadata-removal cache, applies
structural equality to both caches. The analogous bundled-exporter
issue was reported by \code{ericeallen}. Our contribution here is the
controlled evaluation of that remedy on the pinned bundled exporter,
including the separate-cache ablation; we do not claim discovery of
the defect or priority for the two-cache correction.
\src{\href{https://github.com/leanprover/lean4export/issues/58}{Original expression-cache report};
\href{https://github.com/leanprover/lean4export/blob/ad0cfd019e0a43635bb369956371e42454d7e6eb/Export.lean}{pinned two-cache correction};
\href{https://github.com/leanprover/lean4export/pull/59}{patch discussion};
\href{https://github.com/leanprover/lean4/issues/16672\#issuecomment-7212139250}{bundled-exporter second-cache analysis}.}
```

The issue and PR were freshly read through GitHub. PR 59 currently has head `ad0cfd019e0a43635bb369956371e42454d7e6eb`, with `Export.lean` blob `c20ebf5398e56788854b8f0ff574090af0346549`. Issue 58 was opened 24 October 2026, PR 59 28 October, and bundled issue 16672 22 November; the cited second-cache comment is dated 27 November. The commit-pinned code gives immutable implementation evidence; issue and PR URLs preserve authorship and discussion dates.

In the author-contribution appendix, “Claude supplied the exporter fixture and two-cache patch” can become “Claude supplied the exporter fixture and an implementation of the previously reported two-cache remedy.” This preserves the actual implementation credit while separating it from discovery.

### 3. Reconcile the ablation custody statement with the recovered monograph archive

The standalone exporter supplement omitted the historical ablation's per-run receipts; the v8 monograph archive did not. The recovered monograph `manuscript/evidence/exporter-fidelity/` contains all 26 streams, `replay.json`, `ablation.json`, field readbacks and both checker messages per row. Running its original receipt auditor succeeded, with 18 distinct stream digests, 20 submitted-digest matches and 52 archived acceptances; no checker was executed.

Replace the continuation's two sentences beginning “The earlier four-way ablation is historical parent-reported evidence...” with:

```tex
The separate standalone supplement did not retain the earlier
four-way ablation's individual run receipts. They are preserved in this
monograph's recovered evidence package: all 26 streams, their field
readbacks, and both checkers' recorded terminal messages pass the
receipt-level audit. This recovery establishes the retained historical
evidence; it is not a fresh checker replay.
```

### 4. Cite the quantitative transcendence source directly

The new synthesis cites the standalone cutoff paper, but a direct citation after Nesterenko and Waldschmidt would help readers verify the unusually explicit constant. Add a bibliography entry for:

Yu. Nesterenko and M. Waldschmidt, *On the approximation of the values of exponential function and logarithm by algebraic numbers*, Mat. Zapiski 2 (1996), 23–42; English preprint [arXiv:math/0002047v1](https://arxiv.org/abs/math/0002047v1), Theorem 1.

The primary paper was freshly opened at `https://arxiv.org/pdf/math/0002047`; theorem 1 has coefficient **211**, not `2^11`. Applying it with `alpha=n`, `theta=ln(n)`, `beta=sqrt(m/2)`, `D≤2`, `A=exp(b)`, `B=2b`, `E=e` gives the stated conservative `350000 b ln(6b)` exponent. The dyadic Horner width and storage/operation estimates in the companion derivation also check out. The monograph correctly restricts the complexity theorem to that conventional algorithm, rather than the original Lean implementation.

## Claims checked and boundaries retained

| Claim | Finding |
|---|---|
| 24 strict numerical records through `10^11`, maximum 167 | Matches the aggregate README and CSV at `1a2b2fe...`; all 24 threshold endpoints were separately recomputed by CRT coordinates and Smith form in this review. Record status and interval completeness still rely on the original full-coverage receipts. |
| Finite Lean witness bound through `10^7`, strict above 3 | W14 formal audit and actual global source support the exact existential statement. It is neither a least-cutoff enumeration nor a full 100-billion Lean certificate. |
| Global composition | Actual source `W14WaveBGRHGlobal.lean` at `56fb030e...` retains precisely `MiddlePremises` and the explicit Dirichlet nonvanishing proposition. Equality is for a supplied witness, exactly as the candidate says. |
| Expanded explicit formula | W09 checkpoint at `c5ae4447...` supports 32 roots including the earlier 11-root core, real `x≥1`, primitive nonprincipal character, `0<a<1/2`, gamma head retained, summability proved, twelve controlling exclusions still open. Counts are not added together. |
| Statistical continuation | Pinned review supports 394 observed incidences, pooled prediction 317.792889, stratified prediction 366.448479, 63.8465% primary error reduction and 88.67% prior-character incidence reuse. Candidate preserves conditioning, nested endpoints, underprediction and adverse exploratory results. |
| Exporter evaluation | Standalone manuscript supports the separate 24-run stable/nightly matrix, 12 stable Nanoda acceptances, 1.78% raw-byte increase and 10.3% mean export-time increase. These are distinct from the original 26-run historical ablation package. |
| Independent replay | No new finite/global/expanded-formula external-checker verdict follows from these audits. The original joint three-theorem replay is unchanged. |

## New review artifacts

- `README.md`: method, dependency versions, reproduction instructions and scope.
- `recheck_endpoints.py`, `records-through-1e11.csv`, `endpoint-verification.json`: new 24-point exact threshold check.
- `exporter-archival-audit.json`: recovered historical stream/receipt audit, fresh checker verdict count zero.

The original scientific limitations survive the review: the 100-billion record table remains computational, the ten-million Lean result lacks accepted independent export replay, the full producer import closure has restricted custody, and the sharp global theorem retains its analytic hypotheses.
