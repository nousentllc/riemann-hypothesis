# Post-Sernau Dirichlet GRH v1

Author-review whitepaper. The analytic route remains open at the subpower estimate for large products and low harmonics. The manuscript distinguishes its displayed derivations, finite numerical results, prior FM-06 kernel evidence, and external zero-free inputs. The first-harmonic chapter proves a signed bound from the classical fixed-conductor zero-free region and an absolute bound for nearby distinct second factors. Section 8.4 also reduces distant pairs to a signed prime-pair sum with a power-saving error and proves an order-X bound for the absolute sum. Section 8.5 isolates the cancellation from the compensation in the Mellin-frequency representation and gives the fixed-mode zero-free implication. Section 8.6 proves a power-saving estimate for a smooth outer frequency cutoff and a fixed-band zero-free implication for the separate signed factors. Section 8.7 removes the lower product cutoff on a fixed positive band and gives a conditional joint residue test for finitely many isolated rightmost zeros. Section 8.8 isolates a local two-cutoff residue and proves a lower bound for one selected prime-zero term at balanced cutoffs without assuming a gap. It records the remaining diagonal convolution problem. The numerical replay checks the finite identities and diagnostics.

## Reproduce

1. Use Python 3 with NumPy. The included receipt records the run versions. Run python3 replay.py in this directory to recreate replay-results.json.
2. Use LuaLaTeX with Latin Modern and the packages named at the top of the TeX source. Keep Nous-Black.png beside the source. Run three passes of lualatex -interaction=nonstopmode -halt-on-error Post-Sernau-Dirichlet-GRH-v1.tex. The review build used LuaTeX 1.24.0 and SOURCE_DATE_EPOCH=1796659200, FORCE_SOURCE_DATE=1, TZ=UTC.
3. Verify the bundled files before modifying them with shasum -a 256 -c SHA256SUMS or sha256sum -c SHA256SUMS.

The replay compares direct prime-power sums with gap, divisor, and product calculations. It performs exact rational or integer checks for the finite CRT controls and inverse-kernel identity, and uses floating point for prime logarithms and Fourier quadrature. The historical FM-06 proof export and its independent checker receipts are linked in the manuscript.

The editable source and its inputs are in this package. No special Lean installation is required to reproduce the numerical diagnostics.
