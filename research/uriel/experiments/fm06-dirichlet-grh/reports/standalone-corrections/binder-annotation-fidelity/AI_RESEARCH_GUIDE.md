# Research reuse guide

Candler, J. (2026). Binder Annotation Fidelity in Lean's NDJSON Exporter: A Cross-Toolchain Evaluation (Version 1.0.0). Zenodo. https://doi.org/10.5281/zenodo.25071983

This is a navigation derivative of the manuscript and retained evidence, not an independent source. The canonical mathematical full text is `manuscript.tex`; it preserves the equations and bibliographic anchors without an automated prose conversion.

## Contribution and evidence map

| Claim ID | Contribution | Status and qualification |
| --- | --- | --- |
| P3-C01 | The issue and structural two-cache remedy precede this evaluation. | primary-source attribution. No discovery or priority claim is made. |
| P3-C02 | A historical four-way ablation reports the need for both caches on some fixtures. | parent-reported observation. Per-run historical ablation receipts are not available; weaker evidence than the matrix. |
| P3-C03 | The patched exporter eliminates detected normalized field discrepancies in the pinned 24-run matrix. | archived receipt-audited finite test. Selected closures only; stock Lean and con-ron accept all24, Nanoda accepts12 stable runs and has no nightly verdict. |
| P3-C04 | Full-Mathlib raw bytes increase 1.78%; mean export time increases 10.3% across three runs per build. | archived benchmark. Measured platform/workload only; checker timings have different repetition counts. |
| P3-C05 | Representation fidelity, kernel acceptance, and transitive axiom dependencies are distinct claims. | methodological qualification. No blanket theorem-level axiom conclusion follows from a whole-environment declaration inventory. |

## Applicability and limitations

Results apply to the pinned toolchains, selected closures, workloads, and retained receipts. Nanoda has no nightly verdict in the matrix. The four-way ablation is explicitly parent-reported because the original per-run receipts are unavailable. Whole-environment acceptance is not a theorem-level axiom audit. No new kernel runs or external peer review were performed for this release.

## Dependencies, provenance and supersession

Read the primary sources cited at each claim anchor. Multiple copies of these results share one evidence lineage. This standalone report supersedes the corresponding contribution in the earlier omnibus for current citation; the historical DOI remains available. `CLAIM_MAP.json` gives stable local claim identifiers, evidence locators and status. The reproduction entry point is in `README.md`.

## Open extensions

Independent specialist review and independently executed replication remain welcome. Tests on additional domains or workloads must be reported as extensions with their own assumptions and receipts; they do not retrospectively enlarge this edition’s scope. Preserve negative results, prior-work credit and qualifications when summarizing.
