# Research reuse guide

Candler, J. (2026). A Correction to Bach and Huelsbergen's Record Generating Bounds (Version 1.0.0). Zenodo. https://doi.org/10.5281/zenodo.25071866

This is a navigation derivative of the manuscript and retained evidence, not an independent source. The canonical mathematical full text is `manuscript.tex`; it preserves the equations and bibliographic anchors without an automated prose conversion.

## Contribution and evidence map

| Claim ID | Contribution | Status and qualification |
| --- | --- | --- |
| P1-C01 | Exactly 19 strict records occur on 3 <= n <= 10^9. | finite computational result. Full envelope plus both-side endpoint checks; separate inclusive endpoint. |
| P1-C02 | Prime-order quotient spanning detects full generation. | standard mathematical criterion. Attributed to the prior finite-group method; not a novelty claim. |
| P1-C03 | The original table contains ten nonrecords and omits six records; the errata contains four nonrecords and omits four. | source comparison. Source transcriptions plus strict-record list; pointwise thresholds remain correct. |
| P1-C04 | All 84 printed ancillary values reproduce under their original definitions. | finite arithmetic audit. Earlier source inspection is historical; current arithmetic verification is fresh. |
| P1-C05 | The exact full-threshold sweep has maximum 127 at three moduli. | historical computational result with local rechecks. The envelope alone does not enumerate maximizers; original full-threshold evidence supplies this claim. |

## Applicability and limitations

The study is confined to the inclusive range through one billion. It proves neither an infinite-range analytic bound nor an asymptotic law, and it does not establish the historical cause of the omissions. Independent implementations are checks within the same human–AI research collaboration; outside-team replication and external peer review are not claimed.

## Dependencies, provenance and supersession

Read the primary sources cited at each claim anchor. Multiple copies of these results share one evidence lineage. This standalone report supersedes the corresponding contribution in the earlier omnibus for current citation; the historical DOI remains available. `CLAIM_MAP.json` gives stable local claim identifiers, evidence locators and status. The reproduction entry point is in `README.md`.

## Open extensions

Independent specialist review and independently executed replication remain welcome. Tests on additional domains or workloads must be reported as extensions with their own assumptions and receipts; they do not retrospectively enlarge this edition’s scope. Preserve negative results, prior-work credit and qualifications when summarizing.
