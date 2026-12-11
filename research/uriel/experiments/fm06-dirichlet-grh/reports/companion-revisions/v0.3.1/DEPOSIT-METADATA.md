# Batch 3 author authorization packet

**Prepared 10 December 2026, Eastern time.** Both records below are proposals. Release authority rests with Justin Candler. No DOI is reserved. The [release manifest](RELEASE-MANIFEST.json) gives the full SHA-256, byte size and Git blob ID for each candidate PDF, archive and main TeX file.

## Proposed identity and rights for both records

| Field | Proposed entry or decision |
|---|---|
| Resource type, language, version | Publication / Preprint, English, v0.3.1 |
| Creator | Justin Candler, Nous Enterprises LLC, ORCID [0009-0000-8579-5495](https://orcid.org/0009-0000-8579-5495). These fields agree with the previously published FM-06 record metadata. |
| Dates | Manuscript dated December 10, 2026. Set the public deposit date on actual release. |
| Human + AI contribution | Human research direction, scientific and publication responsibility with Justin Candler. Uriel/ChatGPT assisted with derivations, executable checks, source and receipt reconciliation, independent-context internal review, editing and typesetting. The manuscripts describe paper-specific work and evidence limits. |
| License | Proposed CC BY 4.0 for author-controlled manuscript and data, consistent with the inspected published records. Author must approve scope and license for original code, confirm applicable upstream notices and third-party permission where needed. The Apache notices in the W14 supplement pertain to Lean and mathlib. |
| Funding and conflicts | Both declarations await the author's wording. If confirmation changes manuscript text or metadata, rebuild and reissue hashes before deposit. |
| Record relationships | Create each as a distinct preprint if authorized. Use References for the earlier works listed below. Any relationship between the new records can be added after identifiers exist. |
| Inventory | Two files per record, one PDF and one complete editable source-and-evidence ZIP. Each ZIP contains the main TeX, included sources, checks and a SHA-256 manifest. |

## W14

**Title:** From Enumeration to Certification: Scalable Formal Verification of Finite Arithmetic Obstructions

**Description.** This paper constructs a certificate for finite arithmetic exclusions using primitive Dirichlet-character obstruction costs, modular rank witnesses and interval coverage. The accepted finite composition supplies a generating cutoff at most 2(log n)²/(log 3)² through ten million, with equality at three and strictness thereafter. Numerical records through one hundred billion, exact formal records through 63 and the subsequent global conditional theorem have separate evidence. The paper reports all 36 paired benchmark trials, including eight reference timeouts, and documents the scope of available proof receipts and independent checking.

**Keywords:** Dirichlet characters, generating sets, certifying computation, Lean, finite abelian groups, strict records.

**References:** [Monograph v7](https://doi.org/10.5281/zenodo.24949703), [record-moduli correction](https://doi.org/10.5281/zenodo.25071866), [binder-fidelity study](https://doi.org/10.5281/zenodo.25071983).

| Proposed file | Bytes |
|---|---:|
| [FM06_W14_Enumeration_to_Certification_v0.3.1.pdf](w14/FM06_W14_Enumeration_to_Certification_v0.3.1.pdf) | 497,699 |
| [FM06_W14_Enumeration_to_Certification_v0.3.1_Source_and_Evidence.zip](supplements/FM06_W14_Enumeration_to_Certification_v0.3.1_Source_and_Evidence.zip) | 358,983 |

**Decision requested.** Accept W14-01, the added hypothesis that every selected wheel prime is at most the cutoff. The literal predecessor lemma has a counterexample. The checked production paths enforce the proposed qualification. Withhold Batch 3 authorization for this paper until the author accepts the correction and declarations.

## W08/W10

**Title:** Beyond Random Generation: Selection, Weighting, and Transport in Quadratic Character Obstructions

**Description.** The paper examines how character selection and modulus multiplicities change finite counts of quadratic obstructions. An author-recorded local freeze compares hazard summaries conditional on a known cutoff-47 population. In the follow-up modulus interval from two to three billion, an independently implemented enumeration recovered 455,389 signed characters and 1,622,623 incidences. At the prespecified cutoff 97, 394 incidences survived. The pooled and magnitude-stratified forecasts were 317.7929 and 366.4485. Previously represented characters supplied 88.67% of prefix incidences. Retrospective reweighting and hybrid comparisons include adverse subgroup and endpoint outcomes.

**Keywords:** quadratic Dirichlet characters, finite populations, generating sets, incidence weighting, conditional survival, calibration.

**References:** [Monograph v7](https://doi.org/10.5281/zenodo.24949703), [record-moduli correction](https://doi.org/10.5281/zenodo.25071866).

| Proposed file | Bytes |
|---|---:|
| [FM06_W08_W10_Beyond_Random_Generation_v0.3.1.pdf](w0810/FM06_W08_W10_Beyond_Random_Generation_v0.3.1.pdf) | 487,951 |
| [FM06_W08_W10_Beyond_Random_Generation_v0.3.1_Source_and_Evidence.zip](supplements/FM06_W08_W10_Beyond_Random_Generation_v0.3.1_Source_and_Evidence.zip) | 4,354,247 |

**Decision requested.** Authorize the standalone bounded descriptive preprint once the author approves its release metadata and declarations. A prospectively frozen, character-disjoint experiment would answer a further research question.

## Existing Zenodo relationships

| Record | Relationship found in live metadata |
|---|---|
| 24922454 and 24949703 | Monograph v6 and v7, same concept DOI 10.5281/zenodo.24862573. Both reference supplement 24949053 through IsSupplementedBy. |
| 24949053 | Three Verifiable Corrections v2, recorded as IsSupplementTo monograph v6 (24922454). |
| 25071866, 25071897, 25071983 | Standalone record-moduli, Miller cutoff and binder-fidelity works. Each references 24949053. |
| Principal-paper search | Quoted searches for the two main titles returned zero public hits. The identity check cannot see private drafts. |

See the six public metadata extracts and both search responses under [audit](audit). Publication review and private approval decisions are separate from these public observations.
