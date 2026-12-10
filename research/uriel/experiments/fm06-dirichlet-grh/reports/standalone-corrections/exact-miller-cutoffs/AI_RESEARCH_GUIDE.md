# Research reuse guide

Candler, J. (2026). Exact Integer Cutoffs in Deterministic Miller Primality Testing (Version 1.0.0). Zenodo. https://doi.org/10.5281/zenodo.25071897

This is a navigation derivative of the manuscript and retained evidence, not an independent source. The canonical mathematical full text is `manuscript.tex`; it preserves the equations and bibliographic anchors without an automated prose conversion.

## Contribution and evidence map

| Claim ID | Contribution | Status and qualification |
| --- | --- | --- |
| P2-C01 | The exact floor algorithm terminates pointwise for every integer n >= 2. | conventional theorem. Uses Hermite–Lindemann; no GRH assumption. |
| P2-C02 | Distance of 2(log n)^2 to the integers is at least exp[-350000 b log(6b)]. | conventional theorem. Specialization of Nesterenko–Waldschmidt Theorem 1; not a new transcendence measure. |
| P2-C03 | The specified directed-integer algorithm uses O(b log b) working bits and O(b^3 log^3 b) schoolbook bit operations. | conventional theorem. Applies to the specified algorithm and cost model; not a machine-checked complexity result. |
| P2-C04 | There are 1,748 ideal-final-rounding intervals containing 4,185,541 integers through 2^64. | certified finite census. Ideal final rounding is distinct from the complete floating-point evaluation path. |
| P2-C05 | All 7,854 archived exact endpoints and 224 large generated inputs pass; no tested verdict changes. | finite implementation checks. No all-input Python correctness or global parent-proof closure follows. |

## Applicability and limitations

The cutoff and complexity derivations are conventional mathematical proofs, not newly machine-checked Lean theorems. The deterministic primality application assumes the stated coefficient-two GRH-based witness guarantee. Finite code checks do not prove the Python implementation on all natural inputs. No tested primality verdict changed, and platform-specific floating-point observations are not universal error rates.

## Dependencies, provenance and supersession

Read the primary sources cited at each claim anchor. Multiple copies of these results share one evidence lineage. This standalone report supersedes the corresponding contribution in the earlier omnibus for current citation; the historical DOI remains available. `CLAIM_MAP.json` gives stable local claim identifiers, evidence locators and status. The reproduction entry point is in `README.md`.

## Open extensions

Independent specialist review and independently executed replication remain welcome. Tests on additional domains or workloads must be reported as extensions with their own assumptions and receipts; they do not retrospectively enlarge this edition’s scope. Preserve negative results, prior-work credit and qualifications when summarizing.
