# W09 next gate: exact seven-cell replay and parity refinement (staged)

The main sequence remains W14 first. W09's numerical subproblem is independent of the full-domain finite certificate and can be staged without asserting W14 closure. Do not upgrade the sharp-bound claim until both the finite envelope and analytic implication are established at their claimed evidence levels.

Pinned historical source:
- Bach-Theorem-3.tex Git blob c6034d56fbf2985a2c994f228bb8bc710601b0e8.
- public bach-inputs.zip Git blob bbe7e3a26eb86fb759c02b5faf9253d63d18d6f4, SHA-256 e59718c792a7a617e1261ba7f2216e05015bc74c6be3c0c56ae61b5156bb656c.
- original check_margins.py blob 00b6fbd8be370b143104b349197a68a6dc469ba1 and arb-paired.json blob 420e8680eaebced028653ffcaa4b79de9c7068ad.
- rows 6..12 inclusive, exact Decimal endpoints, lower 23.473546180345075, upper 58.04575811833818. Overlap log(10^11+1) and 58. Freeze exact smoothing and primorial counts, do not tune post-result.

## New parity reduction

W06 gives a prime-order annihilator and inflation/restriction preserves exact order. For an odd-parity primitive character of prime order l, chi(-1)=-1, so (-1)^l=1. Thus l=2. For an exceptional prime p not dividing the conductor, chi(p) belongs to {+1,-1}. With the nonnegative C_{p,j} of the original explicit formula, the worst exceptional contribution for odd parity is exactly 2 sum_{j odd} C_{p,j}. This is bounded above by the previous unrestricted angular supremum. If z=p^(-sigma), the odd geometric sums are z/(1-z^2) and z(1+z^2)/(1-z^2)^2; the finite smoothing contribution includes only odd exponents. The conductor-prime contribution F is unchanged. The cost remains max(F, Qodd-c_f log p). Even parity retains the prior general paired bound. The tail for p>=x remains pointwise pessimistic; do not claim it is a realizable character.

## Verification protocol

Use the exact archive and python-flint 0.9.0. Run archived check_margins.py at 160 bits and compare parsed JSON to the archived receipt. Then run the independently formulated seven-cell arithmetic at 256 bits, using z rather than p^sigma and explicit odd sums. Require strict positivity of both old and new bounds, exact domain continuity/overlap, directed cost rounding, and reproduction of old lower margin numerators within one 10^-12 unit; preserve actual numerical drift or failure. No angular mesh. Validate the mathematical premise of the new parity rule separately; it cannot repair an invalid explicit formula.

## Analytic obligations not discharged by arithmetic

1. Verify the contour shift, normalization and multiplicity of zeros, and absolute convergence of the weighted zero sum (e.g. via N(T)=O(T log(fT)) and summation by parts).
2. Re-derive Hadamard real-part identities for primitive complex characters and zeta with exact poles; check reflected derivative signs, character conjugation and the exceptional prime conductor saving.
3. Check that zero at s=0 for even primitive nonprincipal characters is a trivial zero and that -a is away from poles/zeros for 0<a<1 under ERH. Distinguish the missing hypothesis H(x) from the still-assumed ERH.
4. Recheck the LLS Theorem 1.1(1) tail and finite overlap; ensure strict inequality for m>3 and distinction between weak minimum coefficient and infimum for strict witness bounds.
5. Seek independent specialist review; Lean formalization of the explicit-formula route is separate from numerical Arb enclosure.

The new script is staged before execution; no new W09 arithmetic result asserted. W14 remains the primary proof/coverage priority.