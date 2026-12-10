# FM-06 research synthesis and companion manuscripts — v0.2.0

<!-- WAVE_A_ROUTING -->
**Subsequent W09 correction.** The standalone [v0.2.1 paper](../research-synthesis-v0.2.1-w09/README.md) corrects the phase-domain statement. The four-paper v0.2.0 archive and its hashes remain unchanged. Subsequent formal acceptance is recorded in the [current ledger](../../RESEARCH-LEDGER.md).
<!-- END_WAVE_A_ROUTING -->

Justin Candler · Nous Enterprises LLC · 9 December 2026. Working academic manuscripts; author and specialist review pending. This is a catalog and evidence-status update, not a new canonical edition or publication deposit.

| Manuscript | Pages | Contribution |
| --- | ---: | --- |
| The Dirichlet Research Program: A Synthesis of Arithmetic, Analytic, Statistical and Formal Results | 30 | Integrated mathematical progression, W03–W14, source-linked evidence and limitations |
| A Candidate Sharp Conditional Bound for Prime Generation of Multiplicative Groups (W09) | 18 | Explicit formula, analytic remainder bounds, separate interval reconstruction, finite bands and conditional tail |
| From Enumeration to Certification: Scalable Formal Verification of Arithmetic Obstructions (W14) | 26 | Certificate architecture, rank witnesses, block and wheel soundness, scaling and failure analysis |
| Beyond Random Generation: The Statistical Geometry of Dirichlet Character Obstructions (W08/W10) | 20 | Exact quadratic-population decomposition and locally frozen follow-up transport test |

**94 pages in total**, revised from the 61-page v0.1.0 series. W09 and W14 remain below the initial editorial length targets; further expansion is tied to mathematical closure, not pagination. The 187-page v8 monograph, W07 conductor paper and W11–W13 certificate paper remain separate.

## Research results in this revision

The 9 December candidate research checkpoint reports all-order computational coverage through **100 billion (24 strict records; maximum cutoff 167)** at N level, with **318 audited Lean declarations and 175 distinct independently replayed roots** (including definitions and controls). W09 has eight numerically supported finite bands through 10 million, twelve middle cells and a conditional LLS upper tail; the sharp global bound is still a candidate. The new v0.2.0 series adds a separate interval reconstruction, an 82,020-case odd-order arithmetic audit, and a quadratic-obstruction holdout through three billion. Stage B2 is incomplete overall (all six data compilations and 18 optimized trials passed; 10 of 18 reference trials passed). Full finite kernel coverage, scalable quadratic correspondence, independent specialist scrutiny and external replication remain open.

- **W09:** all twelve cells pass for both parities in a separately implemented mpmath.iv numerical formulation with explicit series and analytic remainder bounds; minimum refined odd margin 4.480732991307. Original Arb input provenance is the accepted job [148601156976](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48387299940/job/148601156976). The backend is experimental; this is not a new Lean proof or specialist endorsement. Fresh direct small-band generation checks cover all 22,899 moduli 3–22,901. The last-band historical all-order receipt remains N.
- **W14:** 82,020 odd-order/cutoff cases through 20,000, with 81,903 full and 117 deficient; no disagreements between generated matrix witnesses and direct subgroup-index tests. Two witness mutations rejected. This is a new executable arithmetic audit, not replay of the historical Lean certificates. [Recorded arithmetic summary](odd-rank-stress.json).
- **W08/W10:** a quadratic-only enumeration reconciles historical populations through two billion. At prime 71 in the original holdout, the unweighted positive-sign rate is 46.67% and the incidence-weighted eligible survival rate is 35.40%. The new test interval (2B,3B] uses 455,389 cutoff-47 conductors and 1,622,623 incidences; the magnitude-stratified predictor improves absolute errors over the pooled refit at all four fixed endpoints.

| Cutoff | Observed incidences | Fair-coin | Legacy calibration | Pooled refit | Magnitude stratification |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 67 | 80,841 | 111,628.9375 | 70,889.1123 | 77,591.8392 | 79,006.6892 |
| 79 | 5,676 | 14,771.2422 | 2,661.9084 | 4,953.5175 | 5,437.0406 |
| 97 | 394 | 1,933.8389 | 125.5100 | 317.7929 | 366.4485 |
| 113 | 5 | 64.3769 | 2.0701 | 3.6372 | 4.2719 |

The primary endpoint is cutoff 97; stratification reduces absolute count error by 63.8465% relative to the same-training-population pooled refit. Underprediction persists. Observations are exact; model predictions are approximate; the freeze is local, not externally preregistered. [Protocol transcription](PROSPECTIVE-PROTOCOL.md).

## Custody and reproduction

The four compiled PDFs and 67-file source/evidence package exist as a locally verified ZIP. **Binary/source package transfer into Git remains pending**; this catalog does not link nonexistent files. The local ZIP passed its integrity test and all internal manifest checks, with matching extracted bytes. Use [artifact inventory and SHA-256 identities](ARTIFACTS.md) to bind the exact package when imported. The original full package contains editable TeX, figures, checks, detailed evidence and frozen inputs. The summaries here are not a substitute for those bytes or the historical raw artifacts.

[Claim boundaries](CLAIM-BOUNDARIES.md) · [Stage B2 receipt reconciliation](STAGE-B2.md) · [Historical evidence ledger](../../RESEARCH-LEDGER.md) · [Earlier report catalog](../README.md).

No canonical monograph modification, public DOI deposit, new kernel acceptance, or full-scale formal theorem is implied by this catalog.
