# W09 continuation report packet

The report is generated from the recorded evidence in `resultsinputs.json` and the local `receipts/` bundle. It distinguishes kernel acceptance (K), exact independent proof replay (R), byte custody (I), and engineering controls (E). Pending, failed, and incomplete studies stay visible.

## Deliverables

- [FM06_W09_Continuation_2026-12-10.pdf](FM06_W09_Continuation_2026-12-10.pdf): complete formatted continuation report.
- [FM06_W09_Continuation_2026-12-10.tex](FM06_W09_Continuation_2026-12-10.tex): the exact TeX compiled into that PDF.
- [CONTINUATION.md](CONTINUATION.md): synchronized high-density summary.
- [EXPLICIT-FORMULA-START.md](EXPLICIT-FORMULA-START.md): the source-only investigation, exact twelve-cell parameter readback, and competing routes for the explicit formula. A dated execution note records the subsequent acceptance of three elementary support roots; the original source-only proposal is retained under `receipts/source_review/`. The identity, interpolation, family summability/interchange, and middle exclusions remain open.
- `resultsinputs.json`: machine-readable statuses, source commits, runs, artifacts, proof-stream identities, and exact expected roots.
- `report-template.tex`, `build_report.py`, and `update_result.py`: reproducible source and status update mechanism.
- `receipts/`: small actual receipt copies used by the report validator; raw proof and archive bytes remain in the Git evidence tree identified in the report.
- `report-validation.json`: hashes of the receipt inputs checked during regeneration. Its PASS is report-input consistency only, not a new Lean or replay verdict.

## Update a newly terminal result

Use the real downloaded terminal JSON, not a hand-written substitute. For example, after an accepted full-composition receipt is available:

```bash
python3 update_result.py full_composition \
  --status PASS \
  --receipt /absolute/path/to/global-verdict.json \
  --run-id ACTUAL_RUN_ID \
  --source-commit ACTUAL_SOURCE_COMMIT \
  --artifact-id ACTUAL_ARTIFACT_ID \
  --artifact-bytes ACTUAL_ZIP_BYTES \
  --artifact-sha256 ACTUAL_ZIP_SHA256 \
  --note 'Four actual global roots accepted; MiddlePremises and LLSOutside remain explicit.'
python3 build_report.py --compile --stamp-now
```

Replace each uppercase placeholder with the observed value. The update tool copies the receipt into this packet, verifies accepted status, expected root names, and allowed axiom dependencies, and only then updates the status input. It retains the previous status record. A missing or non-PASS receipt cannot promote a proof study to PASS. A failed update may leave an unreferenced copied receipt but does not change `resultsinputs.json`.

The LLS and conductor jobs use study keys `lls_bridge` and `conductor_budget`; both now have accepted receipts. The actual GRH specialization uses `grh_composition`; the optional elementary-estimates study uses `negative_shift_estimates`. A corrected attempt must carry its actual run/source pin. The retained-attempt table preserves the conductor cast failure, implicit-binder receipt-parser failure, and elementary negative-shift cast/projection failure; subsequent acceptance does not erase that history. Status paths are relative to this report directory so the packet can be regenerated after checkout. `report-negative-controls.json` records the earlier report-validator controls; it is preserved as historical evidence rather than relabeled as a fresh execution.

## Compile and inspect

The build prefers Tectonic if present. It otherwise uses pdflatex, which requires an installed format and TeX package set. Python needs `pypdf` for the final page-count check.

```bash
python3 build_report.py --compile --engine tectonic --stamp-now
pdftoppm -r 110 -png FM06_W09_Continuation_2026-12-10.pdf tmp/pdfs/page
```

Inspect every changed PDF page after an update, especially the status table, artifact hashes, and run identifiers. The PDF is compiled directly from the generated TeX. Do not edit generated TeX or Markdown independently; edit the template or status input, then regenerate.

## Acceptance boundaries

The accepted two-root independent replay covers only `tailArithmetic` and `noStrictAtThree`. The separate 300-second million-domain probe is INCOMPLETE and does not establish dual replay. The full ten-million finite/global replay remains open. A successful GRH-to-LLS bridge retains the precise Dirichlet nonvanishing hypothesis as an explicit argument. The twelve controlling middle analytic exclusions remain open.

This packet is intended for the existing Git repository. The exact archive custody tree and reconstruction command are given in both the PDF and Markdown summary.
