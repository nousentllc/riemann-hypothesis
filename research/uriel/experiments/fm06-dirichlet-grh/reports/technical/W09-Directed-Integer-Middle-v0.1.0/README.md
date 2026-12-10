# W09 — Independent integer-directed middle-cell evaluation

This is a numerical independence experiment, not a replacement for the explicit-formula proof. It removes Arb/FLINT from the twelve positive margin checks using fixed-point integer intervals with scale 10^32 and signed outward division on every arithmetic operation. It uses range-reduced atanh series with absolute geometric tails for logs, Taylor with explicit remainder and repeated squaring for exponential, integer square root, Machin's formula for pi with alternating arctangent bounds. All exact decimal endpoints are parsed as rational inputs.

For s=1+a>1, evaluate M_j=sum_{n>=1} (log n)^j n^{-s}, j=0,1,2, with 1023 terms and rigorous decreasing-integrand integral bounds for the remainder. The tail integrals are exact elementary expressions N^{1-s} times polynomials in log N and 1/(s-1). Thus D_zeta(s)=-M1/M0 and D'_zeta(s)=M2/M0-(M1/M0)^2. No zeta evaluation at negative arguments is needed: reflect the logarithmic derivative and derivative of the completed zeta functional equation, as in the prior classical audit. In even parity the negative-argument gamma differences cancel exactly. In odd parity keep the differences explicitly. Digamma on positive t+512 is bracketed by log(t+512)-1/(t+512) and log(t+512), from the defining harmonic limit and integral test; recurrence moves to t, including negative arguments by one shift. Trigamma is a positive reciprocal-square sum with an integral bracket for its tail and one recurrence shift when needed. These formulas are classical external mathematical inputs; the code does not prove them in Lean.

For each cell, verify its nonintegral x floor, the primorial prime-count limit, every positive prime-power coefficient, disjoint conductor cost and exceptional-prime angular bounds, and both paired parity margins. For odd primitive prime-order characters use the odd-power geometric sum with the paired bound. Integer interval upper endpoints are sorted for top-k costs, lower margin endpoints are rounded down to 10^-12. The ordinary unpaired margins are retained for comparison, not required to pass. The independent execution is deterministic, with no Arb, FLINT, or floating point transcendental calls. The exact math of explicit formula, contour estimates, functional equation, and interval operator lemmas still needs formal proof. Source baseline: pinned arb-paired.json blob 420e8680eaebced028653ffcaa4b79de9c7068ad; cells.json is the exact 12-row subset. This strengthens N independence only, no K or R claim.

## Primary analytic reference anchors
NIST DLMF [§5.5.2](https://dlmf.nist.gov/5.5.E2) (digamma recurrence), [§5.15.1](https://dlmf.nist.gov/5.15.E1) (trigamma series), [§5.15.5](https://dlmf.nist.gov/5.15.E5) (polygamma recurrence), [§5.7](https://dlmf.nist.gov/5.7) (digamma series), [§25.2.1](https://dlmf.nist.gov/25.2.E1) (zeta Dirichlet series), and [§25.4](https://dlmf.nist.gov/25.4) (reflection). The decreasing-integrand integral bounds are derived directly in this report and implementation. All transcendental bounds are directed rather than trusting host floating point functions.

## Wave A · Fixed-input replay and phase domains

The December 10 review preserves the original twelve rows and verdict from commit `a96e7937bb8ec22c4e63a8d7f2824393c7b9436b`. The standalone evaluator now checks the exact cell schema, decimal strings, ordered positive intervals, smoothing range, primorial counts, unique integer floors, adjacency and overlap. It also checks the SHA-256 of the original bytes, including decimal spellings, before the expensive evaluation. The frozen input digest is `cd187bf0cc6ae9d63ccc1fe9d7935f74ec41d39329c85fee7d5bc9e021d71927`. A separate protocol and source version should identify any future replacement cells.

For an exceptional prime define D(θ) = Σ (1 − cos(jθ)) Cⱼ, F = Σ Cⱼ and OF = Σ over odd j of Cⱼ. The unrestricted supremum Q_all is at most the paired upper bound. The restricted maximum Q₂ over {0, π} equals D(π) = 2 OF. Thus Q₂ ≤ Q_all. Odd parity forces order two only after reduction to a prime-order character. For this restricted branch the actual cost is bounded by both Q₂ and the paired upper bound. The ordinary paired checks for both parities remain mandatory.

Two original cells demonstrate why the two costs must remain distinct. For H(d) = Σ over d dividing j of Cⱼ, the evaluator sums the infinite geometric contribution and the finite smoothing terms separately. It uses D(π) = 2[H(1) − H(2)], D(π/2) = H(1) + H(2) − 2H(4), and D(2π/3) = 3[H(1) − H(3)]/2. The following outward-rounded differences are positive.

| Original cell | p | θ | Interval for 10¹² [D(θ) − D(π)] |
|---|---|---|---|
| 1 | 11 | π/2 | [261878868144, 261878868145] |
| 11 | 23 | 2π/3 | [1275885989239, 1275885989240] |

From this directory, run the following commands with Node and Python 3.

```sh
out=$(mktemp -d)
node directed-middle.mjs cells.json > "$out/DIRECTED-VERDICT.json"
cmp DIRECTED-VERDICT.json "$out/DIRECTED-VERDICT.json"
python3 controls.py "$out"
```

The controls retain the four prior mutations and add 21 more. Each rejection must return the expected diagnostic and no verdict. The separate phase output is in `PHASE-CONTROLS.json`. The archived verdict SHA-256 remains `e486f15775de5f55a2f342b73c2092206ba1bf6523020a162d41d66d3f384cf7`. These tests validate numerical behavior at the stated scope. The analytic implications and the character-order argument remain mathematical obligations.
