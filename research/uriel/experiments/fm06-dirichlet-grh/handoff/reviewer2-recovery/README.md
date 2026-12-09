# FM-06: Reviewer 2 revision campaign

8 December 2026 — specialist-review drafts, not a publication deposit.

## Read first

- `manuscripts/01-record-generating-bounds-r2.pdf` (9 pages): record correction, independently implemented full-domain envelope certification, candidate ancillary columns. Historical 1993 scan/definitions remain unverified; actual 2023 errata checked.
- `manuscripts/02-exact-miller-cutoffs-r2.pdf` (8 pages): quantitative separation and polynomial-time exact cutoff, integer Horner reference, finite checks. Mathematical derivation, not a Lean-formalized complexity result.
- `manuscripts/03-binder-annotation-fidelity-technical-report.pdf` (6 pages): archived evaluation of previously reported exporter issue and remedy; not positioned as a novel systems paper.
- `manuscripts/04-verification-claim-adequacy-perspective.pdf` (3 pages): perspective and testable proposal, not an evaluated method. `protocol/claim-adequacy-study.md` contains the prospective design.
- `CLAIM-LEDGER.md` separates completed results, archival observations, reconstructed definitions and open gates.

All four editable LaTeX sources accompany the PDFs. The prior specialist package is retained intact under `evidence/`, including its frozen parent archive. No published artifact or repository has been altered. No messages or comments have been sent.

## Fresh record verification

The new C++ fixed-envelope verifier neither reads the previous implementation nor its threshold array. It checks prime-order character row rank at the claimed prevailing record, using proven exponent and divisibility reductions. It is independently implemented, not an independent research team. The full run checks all n in [3, 999999999] in the sense of the stated mathematical reductions, and directly certifies both sides of every record. It does not rederive the histogram at all moduli. The prior complete same-code exact threshold replay remains distinct evidence.

```
g++ -std=c++17 -O3 -pthread code/verify_record_envelope.cpp -o /tmp/fm06-envelope
/tmp/fm06-envelope 10000000 4 pilot.csv
/tmp/fm06-envelope 999999999 4 full.csv
python code/uniform_hnf_sample.py sample.json
python code/ancillary_columns.py ancillary-output
```

C++ compiler, POSIX environment; Python 3.10+ and SymPy for sample; Python integer arithmetic for ancillary computation. Full run used four workers, ~156 seconds wall time, peak RSS 978432 KiB. CSV row ordering can vary with thread scheduling; sort by first modulus before comparing block coverage/counts. The recorded raw CSV hash binds only the recorded file. The expected sum is 999999997, with zero failures. The direct test counts plus proved reductions must equal the domain size. The program also checks 15,810 direct closure comparisons and all record endpoints in range.

## Quantitative cutoff

`code/exact_cutoff.py` implements the mathematical algorithm using directed integer Horner enclosures. The parent archive contains the 7854 boundary observations; extract the parent from the frozen specialist package, then extract that archive. Run:

```
python code/exact_cutoff.py /path/to/extracted/Three-Verifiable-Corrections-v6 cutoff-result.json
```

The script reads `results/cutoff_float_vs_exact.json`, reproduces all endpoints and evaluates 224 new integers through 8192 bits. See the manuscript for the precision proof using Nesterenko–Waldschmidt (1996), Theorem 1. The practical adaptive precision is much smaller than the theoretical cap. The bound is for the specified dyadic algorithm and does not prove a complexity property of the existing Lean code.

## Prior exporter and prospective method

The relevant benchmark logs, source diffs, regression evidence and old audit code are in the frozen specialist package. The shorter follow-up is in `outreach/Lean-issue-16672-followup.md`; fixtures are provided alongside it. The recorded large checks were not rerun during this revision. `outreach/Bach-email.md` is a draft source request and specialist-review request. No external action has been taken.

Run `python code/mcnemar_power.py` with SciPy to reproduce planning power for the unexecuted protocol. No dataset or empirical accuracy results have been claimed.

## Integrity and build

`sha256sum -c SHA256SUMS` verifies this package. Compile each .tex twice using pdfLaTeX; the final PDFs were built in that manner. The previous source archives were preserved, and the parent manifest was checked (226 entries). The new manifest identifies the revision files, not externally verified publication bytes.
