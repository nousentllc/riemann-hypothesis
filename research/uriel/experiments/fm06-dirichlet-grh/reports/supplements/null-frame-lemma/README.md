# The Change of Directions

**Current report · v3 · 12 pages**

[PDF](NullFrames-Human-Proof-v3.pdf) · [Editable TeX](NullFrames-Human-Proof-v3.tex) · [Reproducibility ZIP](NullFrames-Human-Proof-v3.zip) · [SHA-256 checksums](SHA256SUMS-v3)

A prose companion to [Luke Sernau’s readable Lean development](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh). The note proves the null-frame lemma and derives the divisibility count from the CM normal form. It includes the jet chain rule, the charge argument and coefficientwise integrality after substitution. The CM normal form is an input to the count.

The note gives the exact minimum determinant cost in the four-predicate congruence model and retains Claude’s simpler feasible construction. The exact formula agreed with an independent weighted-cover program on 5,000 seeded cases and 8,748 enumerated configurations. Tightening the intermediate cost leaves open whether the final analytic parameters can be improved. The prose derivation awaits independent specialist review.

## Reproduce

Extract the ZIP and run `python3 scripts/check_exact_minimum.py` from its root. It also includes the earlier cost and coverage controls, their outputs and the pinned Lean file hashes. To build the editable TeX, run LuaLaTeX from `report/` so it can find the logo.

[Shorter-provider assessment](../../../SHORT-GRH-ASSESSMENT.md) · [Earlier source and replay receipt](replay.json)
