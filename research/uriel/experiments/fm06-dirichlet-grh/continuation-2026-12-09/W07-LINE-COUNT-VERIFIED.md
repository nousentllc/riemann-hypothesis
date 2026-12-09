# W07 line-count closure — stock kernel accepted

Proof commit a6bba169f68508ab6d7865182f8c8a4a43907fb2, Lean 4.35.0, mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
- Run https://github.com/nousentllc/riemann-hypothesis/actions/runs/48276342572
- Artifact https://github.com/nousentllc/riemann-hypothesis/actions/runs/48276342572/artifacts/16270197964
- Artifact ZIP SHA-256 (workflow reported): 1999a537b852888be14b9298649f8821defa41d60bee5cd26bbf8f97f48867bc
- Source blob b29456b7fbf129149a7890a1bd85755ed50bb678, SHA-256 0c8de8d7861856d004f2162278774f053287455b1775f6368ac8eb0322853b65.
- Audit blob a77cbb81ada1ffb0344718e34d3004af19bb69e7, SHA-256 8f3b44aba677754d8154adcaf75671e282f833f800069d97b5df8c2792f68615.
- 43/43 declarations accepted; eight negative-control tests pass; only standard Lean axioms or their subsets.

The closed character count and exact conductor-one boundary are now explicit. The line map to cyclic subgroups has fibers of size l-1, so the cardinality relation N = L*(l-1) holds, including empty cases. The elementary rearrangement gives L=(l-1)^(omega(f)-1) for admissible f>1. This rearrangement is not a separate named root. The initial 34 roots already passed both serialized checkers, documented in W07-INDEPENDENT-REPLAY-VERIFIED.md. This commit extends the immutable replay workflow to the full 43-root checkpoint, without changing the proof source; independent acceptance of the last nine is not claimed before the new run concludes. No publication or canonical branch promotion has occurred. No claim of unconditional GRH.
