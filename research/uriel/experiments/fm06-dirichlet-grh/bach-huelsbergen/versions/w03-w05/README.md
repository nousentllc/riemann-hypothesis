# FM-06 W03–W05 — Inverse generating-threshold research

**Research checkpoint, 8 December 2026 (America/Detroit).** Justin Candler / Nous Enterprises LLC, with Uriel (ChatGPT). Not a submitted publication or an externally certified theorem.

## Read first

- `Report.pdf`: mathematical argument, literature engagement, computational result, statistical model, and limitations.
- `Report.tex`, `extension-abstract.tex`, `extension-results.tex`: editable report source.
- `receipts/records-through-1e10.csv`: complete 21-record table (historical normalization columns computed at high precision, displayed to six decimals).
- `receipts/record-extension-summary.json`: exact domain and disjoint coverage accounting.
- `receipts/extended-quadratic-tail.csv`: all 14 moduli having G(n)>127 through 10^10, with exact HNF and primary-rank checks.
- `receipts/quadratic-1e11-minima.csv`: **quadratic-only** frontier through 10^11. Not an all-order global record certificate above 10^10.
- `receipts/statistical-summary.json`, `statistical-sample.csv`, `sample-design.json`, `character-census.csv`: W05 design, outcomes and original-tail census.
- `SHA256SUMS`: integrity manifest for the delivered files.

## Evidence and scope

The baseline through 10^9 comes from the separately delivered source-verified Paper I and Reviewer 2 package. Their exact hashes and source PDF identities are in `inputs/source-identities.sha256`. Selected prior numerical inputs and fixed-envelope receipts are copied into `inputs/`, including prior verifier and local-recheck source. The full predecessor package remains an external dependency for replay of all earlier evidence; the copyrighted journal article and full raw historical threshold array are not redistributed. This campaign does not recompute G(n) at every modulus through 10^10: it excludes all odd-order minimal obstruction moduli at cutoff 127, enumerates quadratic obstruction families, checks the surviving moduli, and uses the previously verified record sequence through 10^9. The two new records have exact local rank and HNF checks. The larger quadratic search does not exclude odd-order obstructions above 10^10. Results are computational and rely on code, reductions and coverage; they are not Lean proofs or outside-team replications.

## Reproduction

Run `bash reproduce.sh` to audit the preserved data and rerun the small positive controls, quadratic search, pointwise checks and W05 sample in a new output directory. For the complete odd-order coverage rerun, use `bash reproduce.sh full`. Requires Linux x86-64, C++17/GCC with `__uint128_t`, Python 3.11+ with SymPy and mpmath. Recorded environment: `receipts/environment.txt`. The full run needs roughly 3 GB of RAM, and used four worker threads; wall time is machine-dependent. No external API or network is required for the computations. Multithreaded CSV rows may be ordered differently; sort by inclusive `first` before comparing. Timing logs and JSON `seconds` fields are not byte-deterministic. Rebuild the report with two `pdflatex` passes in the root directory. `code/finalize_coverage.py` asserts exact zero-failure contiguous coverage before emitting the record claim. `code/validate_campaign.py` includes a cutoff-seven positive mutation control, an exact reconstruction of the 190-modulus original tail, and independent local HNF checks of all fourteen new high-threshold moduli. The cutoff-seven run intentionally returns nonzero because it detects obstructions; this is required for the control. No negative result or aborted run is used as proof of exclusion.

## Review priority

1. Validate the character conductor-product identity and odd-order conductor-shape lemma.
2. Audit the C++ factorization, modular arithmetic, local-coordinate and rank routines; reproduce full coverage with an independent implementation.
3. Review the statistical conditioning and finite-population weighting. The SEs measure sampling uncertainty, not randomness across the deterministic moduli.
4. Compare with additional prior literature and numerical record tables before asserting historical priority. The two large discriminants were previously catalogued.

No manuscript submission, Git update, external correspondence or publication deposit has been made. W06 is prospective.
