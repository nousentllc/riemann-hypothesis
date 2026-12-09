# FM-06 Paper I: original-source verification supplement

8 December 2026. This supplement supersedes **Paper I only** in the Reviewer 2 revision package. The parent archive and the other three manuscripts are unchanged. The original journal scan was provided by Justin Candler and has been read directly. The copyrighted source PDFs are identified by digest but not redistributed here.

## Source results

- Bach & Huelsbergen, *Mathematics of Computation* 61(203), 69–82, DOI 10.1090/S0025-5718-1993-1195432-5: p.69 defines G(n), p.77 prints all 23 rows and the inclusive range, and p.78 supplies the strict-record criterion and both ancillary formulas. Sections 2 and 6 already use prime-order character rank; the new work credits this antecedent.
- Bach, *Errata and Addenda to Published Papers*, 20 February 2023, p.5: 19 rows; Steven Finch credited.
- Visual transcriptions match layout-preserving extracted text and the frozen original/errata n,G pairs. Directed integer arithmetic reproduces all 84 printed ancillary values. New full-group BSGS/HNF evaluations cover the 27 distinct printed moduli, two additional strict records, and n=10^9. All 30 point checks pass.
- The existing full exact-threshold and independent envelope scans cover n=3..999999999; the extra endpoint G(10^9)=11 closes the authors' inclusive interval without altering either scan or its digests. There are still 19 strict records and maximum 127.
- Exact rational means a′: 1993 rows 1.187062132..., 2023 rows 1.251259311..., strict record rows 1.266508060.... The aggregate mean of G on 3..10^9 is 13.032222082..., agreeing with the 1993 reported 13.032 at the published precision.

## Reproduction

Use Python 3.10+, SymPy, Poppler `pdftotext`, and the original two PDFs. Extract the previous Reviewer 2 package, then its frozen specialist package and that package's parent archive. Run:

```sh
python source_audit.py \
  --original /path/to/S0025-5718-1993-1195432-5-2.pdf \
  --errata /path/to/errata.pdf \
  --revision-dir /path/to/FM06_Reviewer2_Revision \
  --parent-sweep-dir /path/to/Three-Verifiable-Corrections-v6/subgroup-record-sweep \
  --prior-point-audit /path/to/Nous_FM06_Specialist_Drafts/audit/point-recheck.json \
  --out /path/to/fresh-source-audit
```

The script uses the previous exact_cutoff.py and uniform_hnf_sample.py for directed rounding and local HNF checks. It compares the visual table transcriptions with PDF extraction and the old baseline CSVs; it does not rerun either billion-modulus sweep. See the Reviewer 2 package README for full sweep and envelope replay instructions.

## Release status

The source-access and ancillary-definition gates are resolved. Remaining gates are external specialist review, independent outside-team reproduction, and final author approval. This is not a submission, deposit, or an assertion of peer review. The outreach draft is unsent. All files in this supplement are listed in SHA256SUMS. The new PDF was compiled twice after the final edit; no undefined citations or references or overfull boxes were reported, and its rendered pages were inspected.
