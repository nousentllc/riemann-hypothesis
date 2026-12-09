# Claim boundaries — W03–W05

| Claim | Evidence | Status / limitation |
|---|---|---|
| Obstructing modulus is a multiple of a primitive prime-order conductor times its suppressed nonresidue primes | Report, Proposition 1; character-group quotient argument | Mathematical deduction from classical theory. Priority not established; not Lean-formalized. |
| Quadratic search at y=127 through 10^11 yields 144 primitive characters | quadratic_conductor.cpp, candidates/minima CSV, brute pilot, cross-cap and independent Kronecker checks | Completed exact finite computation, quadratic only. |
| 21 strict records through 10^10; new thresholds 131 and 139 | Source-verified predecessor, all-order exclusion receipts, sorted coverage assertions, exact HNF and rank checks of the 14 surviving moduli | Completed computational record certificate; not a complete threshold array and not external replication. |
| The 10^11 quadratic frontier contains later minima with full local G=149,157,167 | quadratic-1e11-minima.csv and endpoint-controls.json | Exact pointwise full thresholds and quadratic-class minima only. Not all-order strict records above 10^10. |
| Original 190 moduli G>=101 recovered from 75 quadratic characters at y=97 | campaign-controls.json; character-census.csv; prior point-recheck.json | Completed original-tail census and independent reconstruction. No asymptotic dominance theorem. |
| 9/19 original records require suppression | character-census.csv | Exact finite observation. |
| Exact population mean 13.032222082, SD 8.20961816 | Archived reproduced histogram plus separately checked G(10^9)=11 | Reuses earlier verified distribution; no new full threshold sweep. |
| Conditional null mean exceeds observed mean in every sampled stratum; weighted paired gap -1.18757 | statistical_audit.py, sample-design.json, statistical-sample.csv, statistical-summary.json | Fresh stratified diagnostic. Numerical evaluation of exact rank CDF; design SE, not a stochastic-model prediction interval. |
| Expected G>=101 count under conditional null ~3,633 vs observed 190 | statistical-summary.json and prior histogram | Estimated expectation over moduli; does not require independence across moduli. No tail probability test for the model as a whole. |
| Historical originality | Report literature section | Targeted literature and sequence review; no universal novelty assertion. Known discriminants credited. |
| W06 / independent external review | Not performed | Prospective. No publication/contact or repository mutation. |
