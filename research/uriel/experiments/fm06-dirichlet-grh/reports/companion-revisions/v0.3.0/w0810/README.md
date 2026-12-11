# Beyond Random Generation
## Selection, weighting, and transport in quadratic character obstructions

**Research manuscript v0.3.0 — 10 December 2026**  
Justin Candler / Nous Enterprises LLC. Internal AI-assisted scientific and editorial revision; author and external specialist review remain pending. This package does not constitute a new prospective experiment or external replication.

The manuscript studies why a conditional uniform-rank model misses rare quadratic obstructions and whether estimated survival rates transport to larger modulus intervals. Its primary prediction target is the number of **character–modulus incidences**. Primitive-character counts and distinct obstructed-modulus counts are separate quantities.

## Current manuscript and results

- `pdf/FM06_W08_W10_Statistical_Obstructions_v0.3.0.pdf`: 24-page revised manuscript, including scientific methods, complete endpoints, overlap analysis, and reproduction appendices.
- `source/w0810.tex` and `source/w0810-new.tex`: editable main text; all required TeX inputs and figure PDFs are under `source/`.
- `CLAIM-LEDGER.md`: current claim boundaries and supporting files.
- `SOURCE-MANIFEST.md`: frozen-input and recovered-source provenance.
- `REVISION-NOTES.md`: substantive corrections from v0.2.0.

The primary follow-up at cutoff 97 contains 394 incidences. The magnitude-stratified predictor gives 366.4485 versus 317.7929 for a pooled refit on the same training population, reducing absolute error by 63.85%. It improves the four aggregate endpoint errors while underpredicting all four. These are nested arithmetic populations, not four independent replications.

The follow-up has 455,389 signed-discriminant primitive characters but 455,351 distinct absolute conductor values. Previously represented characters account for 271,562/455,389 of its support and 1,438,796/1,622,623 of its prefix incidences (59.63% and 88.67%). A separately labeled, post-outcome diagnostic shows that aggregate improvement does not imply improvement within every subgroup. At cutoff 67 the stratified estimate is slightly worse for previously represented characters. The historical `conductors` CSV fields count characters, including separate positive and negative discriminants; their names and bytes are preserved.

## Package layout and preservation

| Directory | Contents and status |
|---|---|
| `source/`, `pdf/` | Current standalone manuscript only |
| `checks/` | Frozen original statistical code plus new retrospective review runners and figure generator |
| `evidence/` | 17 unchanged statistical input/outcome files, including the original local freeze |
| `historical/w10/` | Pinned original transport implementation, original text receipts, original manifest, and recovery provenance |
| `verification/replay-2026-12-10/` | Fresh historical/prefix/outcome censuses, alternate-wheel outputs, original prediction replay, logs and receipt |
| `verification/statistical-audit-2026-12-10/` | Exact fractions, decompositions, complete overlap and exploratory subgroup outputs, independent bounded control |
| `verification/legacy-transport-2026-12-10/` | Fresh original three-domain transport replay and comparisons |
| `verification/build/` | Final build logs and PDF metadata/inspection receipt |
| `baseline/v0.2.0/` | Entire original 67-file series packet, preserved byte-for-byte; its other manuscripts are archival context, not current deliverables |

`baseline/v0.2.0/BASELINE-INVENTORY.json` records the original files. The original manifest and all 24 original evidence files remain there. The active tree omits unrelated companion source/evidence; the exact list is in `verification/active-scope-curation.json`. Compiled executables, TeX intermediates, redundant scratch attempts and contact-sheet images are omitted from the final package; retained scripts regenerate the required computations. Raw frozen evidence is never overwritten by the review runners.

## Verify and reproduce

Run from the extracted package root. Python 3.10+ and a C++17 compiler are sufficient for numerical checks; the supplied runners use GNU/Linux/POSIX resource controls. The recorded execution used Python 3.12.16 and GCC 14.2.0. Census processes are capped at 60 CPU seconds, 90 wall-clock seconds and 1.5 GB address space. These are execution guards, not portable performance guarantees; the largest census bit-vector alone uses about 375 MB.

```sh
sha256sum -c SHA256SUMS
sha256sum -c evidence/prospective/FREEZE-SHA256SUMS
(cd baseline/v0.2.0 && sha256sum -c SHA256SUMS)
(cd historical/w10 && sha256sum -c SHA256SUMS)
python3 -B checks/replay_review.py --output verification/new-replay --alternate-wheel
python3 -B checks/review_statistics.py --output verification/new-exact --small-census verification/new-replay/small/census-summary.csv
python3 -B checks/replay_legacy_transport.py --output verification/new-legacy
```

Each audit output directory must be new. The original `analyze_decomposition.py` writes relative to its package; `replay_review.py` therefore runs it only in a disposable reproduction tree. Do not run the historical `reproduce.sh` in the preserved historical directory if you intend to keep those receipts immutable.

The principal fresh checks passed: five integer output files were byte-identical; both alternate-wheel comparisons matched; original binary64 predictions reproduced exactly; 1,212 decomposition rows, 60 transitions and 195 rational mixture identities reconciled. A different rational implementation reconstructed all 16 model–endpoint expectations. Its largest difference from archived binary64 accumulation was 0.0000012841046555 incidences, with agreement at four displayed decimal places. A separately implemented complete census through one million agreed with the C++ implementation. It also reconstructed full follow-up outcomes conditional on the supplied prefix. The recovered original transport code reproduced all 45 prime rows, the frozen training integers and predictions within the recorded tolerance. Timings in the receipts are not comparative benchmarks.

## Build figures and manuscript

Matplotlib is required only for figure generation. The included figure PDFs and tables already support a manuscript build. To regenerate the revised figures/tables from included evidence and exact-review results:

```sh
python3 -B checks/render_review.py
bash build.sh
```

`build.sh` runs three `pdflatex` passes with shell escape disabled. Install TeX Live with Latin Modern, amsmath/amssymb/amsthm, mathtools, booktabs, tabularx, longtable, array, geometry, microtype, graphicx, xcolor, fancyhdr, xurl, hyperref and caption. The build writes intermediates under `build/` and the PDF under `pdf/`. Engine/font versions and metadata may change PDF bytes. Numerical reproduction does not require TeX or Matplotlib.

## Limits that remain

The current runs revisit known outcomes. Preserved hashes establish content identity, not independently verified historical chronology, blinding or preregistration. Shared primitive characters reuse signs across disjoint modulus intervals. The support-origin subgroup analysis is exploratory and post-outcome; it does not refit or replace the original predictions. No causal fractions, independent Bernoulli sampling model, p-values, asymptotic theorem or all-order generation claim is inferred.

The full large-domain census relies on the reviewed classical discriminant enumeration. Alternate wheels share core code. The independent Python census covers a smaller complete domain; its full-prefix transition check cannot detect a character omitted from that prefix. The historical M0 rank-null full census remains linked archival evidence and was not reexecuted. No new Lean proof execution, all-order hundred-billion campaign or external specialist review occurred.
