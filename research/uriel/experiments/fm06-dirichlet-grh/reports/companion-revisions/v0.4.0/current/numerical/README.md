# Twelve-cell middle-bound numerical resolution

This isolated review uses the twelve original exact W09 cell inputs and the **paired bound over all phases for both parities**. It does not alter the prior manuscript, inputs or frozen outcomes. The optional quadratic/odd refinement is unnecessary for the certified positive margins.

## Results

- The previously missing current-environment Arb phase audit passed both cases at 256 and 384 bits.
- A new 256-bit directed-dyadic implementation, using only Python integers and exact fractions for the mathematical calculation, generated all twelve paired certificates.
- Minimum certified margins: **17.114226387959 even**, **4.077466734281 odd**.
- A small exact checker validated all twelve complete prime lists, 2,728 prime-cost entries, threshold sums, parameter bounds and 24 strict margins. It rejected omission of a prime and understatement of the threshold sum.
- A different numerical route using direct Arb zeta Taylor coefficients at positive and negative arguments, and lgamma coefficients, corroborated every retained per-prime enclosure and aggregate bound at 384 bits.

These are numerical certificates **conditional on the analytic defect inequality**. They do not by themselves prove the universal implication from Dirichlet nonvanishing to the twelve `MiddlePremises` fields. No Lean execution or independent proof-byte replay was performed in this task.

## Reproduce

Python 3.10+ standard library suffices for the directed-integer computation and exact checker. Use a new output directory:

```sh
python3 -B checks/certify_middle.py --output new-certificate
python3 -B checks/check_certificate.py new-certificate --output new-exact-check.json
```

The two Arb checks additionally require python-flint 0.9.0:

```sh
python3 -m pip install --target vendor --only-binary=:all: python-flint==0.9.0
PYTHONPATH=vendor python3 -B checks/check_phase_domains.py
PYTHONPATH=vendor python3 -B checks/crosscheck_arb.py new-certificate --output new-arb-check.json
```

A bounded installation into the task-local `vendor/` succeeded in one attempt. No shared runtime was changed. The optional installed `vendor/` environment is excluded from the portable source/evidence manifest; it can be regenerated. No numerical computation requires networking once dependencies are present.

## Files

- `NUMERICAL-REVIEW.md`: mathematical derivations, uniformity argument, bounds and unresolved formal obligations.
- `checks/dyadic_interval.py`: outward integer interval arithmetic and elementary functions with explicit remainders.
- `checks/certify_middle.py`: twelve-cell numerical formula, complete prime costs and threshold certificates.
- `checks/check_certificate.py`: small exact checker for the certificate's integer/rational implication.
- `checks/crosscheck_arb.py`: independent backend and special-function route.
- `checks/check_phase_domains.py`: unchanged phase-domain source from the corrected manuscript.
- `evidence/`: unchanged copies of exact inputs and archived reference values.
- `directed-integer-certificate/cell-*.json`: complete numerical certificates.
- `threshold-certificates.csv`: compact arithmetic handoff, all integer fields at scale 10^12.
- `receipt.json`, logs and cross-check JSON files: actual execution scope and outputs.

The `base_upper` field stores an entire interval for the bounded base expression, despite its historical-style name; the `hi_num` endpoint is its upper enclosure. Every dyadic interval specifies its integer numerator endpoints and denominator `2^den_pow2`. The decimal threshold and margin integers use the explicitly recorded scale 10^12. No printed decimal is read back as an exact proof value.
