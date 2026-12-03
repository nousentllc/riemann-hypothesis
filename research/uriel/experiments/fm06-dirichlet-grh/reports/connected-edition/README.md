# The Finite Proof and the Open Premise

Justin Candler, independent researcher, Nous Enterprises. Connected research edition, 3 December 2026.

The PDF is organized by the dependency between claims. Chapters 1–4 develop the exact witness statement, original finite schedules, local certificates and conditional consequences. Chapters 5–7 follow the independent nonvanishing provider through source identity, bounded replay and the three full-root export attempts after the original loader failure. Chapter 8 distinguishes the remaining formal and experimental obligations. All sixteen Linux attempts, including six attempts that ended before independent checking, are indexed in `linux-run-inventory.csv`.

The publication-era technical PDF is preserved as separate material. The ZIP contains byte copies of the 57-, 90- and 94-topic sources and PDFs, plus the two still-earlier version pointers in `early-coverage.csv`. Cross-references for the newer histories appear in `coverage.csv`. The completed new manuscript is a single editable LuaLaTeX file. Build inputs are the original Nous image and the two PDF figures. The working case accounts were reorganized from earlier research records and chapter-level interpretation was newly written. Editorial assistance and the original Claude contribution are disclosed in the abstract.

## Verify the package

From an extracted ZIP, run the following. Python 3.9 or newer suffices for integrity checks.

```sh
python3 verify_bundle.py
```

To rebuild the paper, install LuaLaTeX with the LaTeX packages named in the source (including xurl), then run the included driver. It makes three typesetting passes. The extra flag builds again from only the manuscript, two figures and logo in a clean directory. Use the exact tool versions in `standalone-build.json` for a comparison to the archived PDF.

```sh
python3 build.py --verify-copy
```

To rebuild the plots, run `python3 figures/figures.py` in an environment with Matplotlib. The script consumes the two included CSVs. To regenerate both CSVs from the thirteen local comparison receipts, run `python3 figures/figures.py --extract evidence`. The receipt digest inventory is in `figures/input-sha256.json`. The ZIP includes the numeric inputs, sixteen raw terminal logs, two terminal job records and the comparison receipts. Job URLs and workflow commits are in the run inventory. The paper identifies the original finite proof streams by their source records; the multi-gigabyte proof streams and third-party dependencies are acquired separately. Rebuilding the PDF verifies the document build; it does not repeat theorem checking.

`edition-verification.json` records page counts, chapter spans, integrity checks, and the digest of the original cover logo. `legacy-editions.json` records the stable manuscript versions reviewed. In the run ledger, a missing checker time means that the relevant checker did not reach a terminal verdict, with the reached stage and outcome distinguished in the other fields.
