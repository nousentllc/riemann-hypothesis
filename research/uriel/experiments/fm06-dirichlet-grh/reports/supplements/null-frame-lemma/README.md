# The Change of Directions

A prose companion to [Sernau’s readable Lean development](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh), prepared by Claude under Justin Candler’s direction. See the [shorter-provider assessment](../../../SHORT-GRH-ASSESSMENT.md) for how that development supplies the analytic premise in FM-06.

[Report (PDF)](NullFrames-Human-Proof-v1.pdf) · [Editable TeX](NullFrames-Human-Proof-v1.tex) · [Reproducibility ZIP](NullFrames-Human-Proof-v1.zip) · [Replay receipt](replay.json)

The note presents a prose proof of `New.exists_newDirection_dvd`. It also derives `New.Parameters.norm_jet_minorProd_le_of_isChargeExponent` using the jet chain rule, the integrality result and the CM normal form identified in the note. We fetched `NormalForm.lean`, `NullFrames.lean` and `Count.lean` from the cited commit and matched all three SHA-256 digests.

The included exact-rational script checks the cost and coverage conditions for the choice of congruences. Our rerun reproduced its output byte for byte. All 3,000 trials satisfied the cost identity and coverage conditions. Exhaustive search within each of 150 sampled small configurations found 125 where a covering choice costs strictly less than the stated deduction. The implication for the downstream divisibility bound remains open. The replay checked the Python experiment and source provenance. The prose argument awaits specialist review.

To repeat the computation, extract the ZIP and run `python3 -I scripts/check_congruence_choice.py` from its root. The included TeX can be built with XeLaTeX from `report/` alongside the logo.
