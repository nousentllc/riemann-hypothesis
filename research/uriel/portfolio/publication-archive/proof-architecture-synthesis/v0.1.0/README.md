# From Proof Architecture to Certified Knowledge

Author-review research synthesis v0.1.0 — Justin Candler / Nous Enterprises LLC, with AI research and editorial assistance disclosed in the manuscript. Evidence through 9 December 2026.

## Included

- `manuscript.tex`: complete editable LaTeX source (including vector diagrams, tables and bibliography).
- `inventory.tex`, `study-inventory.tsv`, `build_inventory.py`: 55 historical study entries with exact source pins and README blob identifiers. The script regenerates the two inventory files.
- `From_Proof_Architecture_to_Certified_Knowledge_v0.1.0.pdf`: compiled author-review draft.
- `OUTLINE.md`: successive organization passes and final chapter-level plan.
- `REVIEW-NOTES.md`, `CLAIM-LEDGER.md`: source review and evidence boundaries.
- `PUBLICATION-REGISTER.md`: revision and scientific-closure gates for the earlier papers and present specialist research.
- `check_synthesis.py`, `checks.json`: newly executed small numerical controls and exact/approximate results, distinguished by scope.
- `SHA256SUMS`: integrity manifest for the delivered files (excluding itself).

## Build and verify

```sh
sha256sum -c SHA256SUMS
python3 build_inventory.py
python3 check_synthesis.py > reproduced.json
python3 -c 'import json; assert json.load(open("checks.json")) == json.load(open("reproduced.json"))'
latexmk -pdf -interaction=nonstopmode -halt-on-error manuscript.tex
```

The control program needs Python 3.10+ and standard library only. The PDF uses a conventional TeX Live installation with newtx, AMS math, TikZ, hyperref, xurl, tabularx and longtable. Recompilation may change timestamp or PDF bytes; compare content and review layout. Run integrity validation before regenerating files. No internet or model API is required to rerun the included small controls. The bibliography and inventory link to separately preserved original sources; this is not the complete historical dataset/proof-export bundle. No new proof-kernel replay was conducted here.

This is a distinct synthesis of the Riemann-related program, not a replacement for FM-06 v8 or the four companion manuscripts. No journal submission, public deposit or Git write is implied. Publication candidates are proposed and require author approval, external review, prior-art checks and venue-specific policy review. See the review notes for coverage and limitations.
