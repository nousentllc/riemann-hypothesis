# W07 verified checkpoint and CRT/divisor-sum continuation

## Verified immutable checkpoint

- Commit: 691fe0d2a49caff1f8fa31f279eab13e57ea4f8a
- Workflow: https://github.com/nousentllc/riemann-hypothesis/actions/runs/48271234568
- Artifact: https://github.com/nousentllc/riemann-hypothesis/actions/runs/48271234568/artifacts/16266163778
- Artifact SHA-256 (reported by workflow): c8253e3015abd6c3a0647f544e74dfc6ef6b494e6154c0c1b6f57ab7e5e6f5d7
- Lean: 4.35.0; mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
- Source blob 02b1c5a70d6dc23fb8c31ff3a0ab02b579c12324; source SHA-256 1062212d54efc24ae97dfcc03bfa3ca964d700fd5303d2f67d91fa49a87abc5c.
- Audit blob 4235d3d7c0dd22f19a176fae97aa1b242e151343; audit SHA-256 98ca71abf6cb31556ae2d45ba12ed0b4c4aeb104a993de13db20ff7f5ab3319a.
- 15/15 audited declarations accepted; each depends only on propext, Classical.choice and Quot.sound. Eight audit regression/negative-control tests passed. This is stock Lean source verification, not independent proof-export replay.

This supersedes the candidate status for the five named fiber/cyclic torsion declarations at the immutable commit above; the original candidate report remains preserved.

## Next proof obligations (candidate)

Add powerTorsionEquiv, torsionCountMulCoprime, torsionCountCoprimeTotient, twoPowerOddTorsionCount and torsionCountDivisorSum. CRT is applied at the unit-group level using the pinned ZMod.chineseRemainder and MulEquiv.prodUnits, followed by finite duality. The divisor-sum identity partitions the finite torsion subtype by conductor and applies the verified primitiveTorsionFiberCard. The special 2-primary branch is discharged through coprimality, not an invalid cyclicity assertion.

If these candidates pass, the remaining formal arithmetic is Möbius inversion (or a divisor-sum uniqueness induction), prime-power totient simplification, multiplication of local primitive counts, exact-order restriction at n>1, and the free action of nonzero powers for line counts. Do not claim global sufficiency or a fully verified counting formula until these gates pass. No claim of unconditional GRH.
