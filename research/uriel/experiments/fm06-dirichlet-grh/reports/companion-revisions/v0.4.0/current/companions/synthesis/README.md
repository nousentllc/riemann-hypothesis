# The Dirichlet Research Program — v0.4.0

Status-consistency revision, 10 December 2026. This edition updates the synthesis to the completed classical sharp-bound proof and its newly checked finite proof components. The statistical study, exact censuses, benchmark observations, exporter analysis and exact-rounding discussion are preserved.

## Current interpretation

Under the precise nonvanishing hypothesis P, the W09 companion proves the sharp bound G(n) ≤ 2(log n)^2/(log 3)^2 for all n≥3, with equality exactly at n=3. It uses the accepted sufficient finite result and tail, a complete classical middle comparison, and exact directed-integer certificates for all twelve original cells.

The accepted global Lean theorem still takes MiddlePremises and P. Its full P → MiddlePremises implementation has not been supplied. New K/R gates establish a narrower finite integer certificate (72 scalar facts, 192 declarations, no axioms) and five generic real threshold/conductor-saving lemmas (7,484 declarations with the standard three axioms). They do not interpret the transcendental numerical enclosures.

No statistical experiment was added for this revision. Full ten-million, analytic and global proof replay remain distinct from the new small replay gates.

## Contents

- pdf/FM06_Research_Synthesis_v0.4.0.pdf: revised manuscript.
- source/: complete editable TeX build inputs.
- evidence/ and the original numerical sources under checks/: unchanged supporting evidence and calculation sources from the prior synthesis packet.
- checks/check_status.py: new status, preservation and proof-identity audit.
- checks/build_pdf.py: recorded build helper.
- STATUS-CONSISTENCY.json, BUILD-RECEIPT.json and PDF-REVIEW.json: executed audit and build/visual-review records.
- source-changes.diff: exact changes relative to the frozen v0.3.0 source.

The W09 proof, interval certificate and proof streams are supplied in the companion W09 package. Their scope is summarized here and cited in the manuscript; the large proof data are not duplicated in this companion folder.

## Reproduction and limits

Build source/synthesis.tex with pdflatex three times in the source directory. The helper records the task-specific TeX runtime configuration.

The new status audit compares against the exact frozen v0.3.0 TeX inputs and evidence-hash inventory preserved under evidence/baseline-v0.3.0-*, and verifies the two shared W09 replay records. No older workspace tree is needed. It checks byte-for-byte preservation of the statistical, arithmetic, benchmark, exporter and Miller-review content. The original scientific reproduction scripts retain their original scope and are not rerun merely to produce this status edition.

This manuscript records internal research and review, not external peer review or a proof of GRH. It does not alter the older deposited editions or assert a new DOI.
