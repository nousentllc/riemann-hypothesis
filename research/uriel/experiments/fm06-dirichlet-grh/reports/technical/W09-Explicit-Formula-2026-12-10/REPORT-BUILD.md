# FM06 W09 continuation technical report

The self-contained editable source is FM06_W09_Explicit_Formula_2026-12-10.tex.
The matching eleven-page PDF is FM06_W09_Explicit_Formula_2026-12-10.pdf.

This report is a distinct continuation. It does not alter the original W09
report or the version-8 synthesis. Scientific results are pinned to the
accepted core, expanded analytic and literal global receipts in report_data.json.
New independent replay remains NOT_RUN; all twelve original middle exclusions
remain open. The 32-root expanded audit includes the 11-root core.

## Rebuild

With Python 3 and a standard TeX Live installation providing pdfLaTeX:

    python3 build_report.py

The builder validates root counts, exact standard axiom inventories, the two
remaining global premises, twelve-object local/hosted identity and custody
scope before generating the TeX. Its --refresh option is only for the original
study workspace: it replaces the adjacent snapshots from parent study records.
It performs no network or Git mutation.

This runtime initially shipped TeX packages without generated formats and
font maps. The builder can generate a private tex-runtime/ cache from those
installed packages. This disposable cache is not a scientific deliverable.
Normal TeX Live installations use their existing format.

For rendered-page review and validation:

    mkdir -p rendered
    pdftoppm -png -r 110 FM06_W09_Explicit_Formula_2026-12-10.pdf rendered/page
    python3 validate_report.py

Validation also requires PyMuPDF (fitz) and Poppler (pdfinfo). VISUAL-REVIEW.json
records the preparer's actual inspection of all eleven rendered pages and is
bound to the exact PDF and image hashes. A new PDF requires fresh inspection
and a corresponding review record before validation can pass; the validation
script does not manufacture a visual acceptance.

## Retained provenance and validation

- report_data.json, method_source.md and INPUT-SNAPSHOT.json: frozen source
  data and input identities.
- EXACT-MIDDLE-CELLS.json: original endpoint and smoothing strings, preserved
  without rounding.
- STATEMENT-REVIEW.md and .json: review against accepted statements.
- MIDDLE-INTERFACE-REVIEW.md: earlier source review and remaining chain.
  Its candidate-status descriptions are superseded by the final statement
  review and terminal receipts.
- LOCAL-HOSTED-OBJECT-READBACK.json: twelve byte-identical local and hosted
  objects, reproducibility with the same Lean implementation.
- LOCAL-DEVELOPMENT-MANIFEST.json: fifteen retained development attempts.
- BUILD-VALIDATION.json, PDF-VALIDATION.json and VISUAL-REVIEW.json:
  document checks and rendering review.

Report validation is not an additional K or R mathematical verdict.
The six exact producer archives are preserved by custody commit
9ea37b9fc8cceb2be4db4ddf97a05df304a0a6fa. This report references their
existing custody rather than duplicating the archives.
