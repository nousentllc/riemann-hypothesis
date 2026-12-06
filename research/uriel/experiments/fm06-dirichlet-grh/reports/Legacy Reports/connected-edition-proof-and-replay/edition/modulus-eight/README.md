# From two generators to a proof about the scheduled block

The units modulo eight are 1, 3, 5 and 7. The proposed generators 3 and 5 reach 7 by multiplication. Lean accepts that witness by reduction. The scheduled block also computes its logarithmic cutoff and constructs its own generator list, [3,5,7]. The separate proof in `VerifiedBlock.lean` checks that actual computation. Applying the upstream soundness theorem gives `LLS.Good2 q` for every q in [8,9). The public historical record includes the rejected attempt to close the full block by reflexivity. [Original accepted and rejected controls](https://github.com/nousentllc/riemann-hypothesis/tree/a8bf5cd2a4b4abc7b3eb8e06057f50113e34c371/research/uriel/experiments/fm06-dirichlet-grh/records/block8)

## Prepare the sources

Start from an extracted copy of the ZIP. Set `FM06_LEAN_BIN` to the absolute directory holding your Lean 4.36.0 tools and `FM06_LLS_CHECKOUT` to a new checkout path. Export both variables so the driver can read them. Use the same variables with an existing matching build. The setup uses public Git fetches and checks the eight recorded source hashes. It preserves the original manifest origins. The Darwin binary identities are in [the toolchain record](../receipts/toolchain-darwin.json). Linux uses its platform binaries from the same compiler commit; record their hashes when sharing a result.

```sh
python3 -B modulus-eight/prepare_sources.py "$FM06_LLS_CHECKOUT"
python3 -B modulus-eight/prepare_sources.py --verify-only "$FM06_LLS_CHECKOUT"
export PATH="$FM06_LEAN_BIN:$PATH"
(cd "$FM06_LLS_CHECKOUT" && lake exe cache get Mathlib && lake build LLS.Bach2.Sound)
```

Git and HTTPS access are needed for a new checkout. The final command uses Mathlib's compiled object cache. An existing built LLS checkout with matching sources can start at elaboration. For a historical tarball checkout without Git metadata at the root, compare the listed file hashes directly and verify the dependency commits. [Baseline acquisition and cache record](https://github.com/nousentllc/riemann-hypothesis/tree/a8bf5cd2a4b4abc7b3eb8e06057f50113e34c371/research/uriel/experiments/fm06-dirichlet-grh/records/baseline/report/BUILD_CLOSURE.md)

## Elaborate, export and check

Use a disposable copy of this directory for generated output. From that copy run

```sh
python3 -B check.py witness 120 lean -o ApiGenerators.olean ApiGenerators.lean
python3 -B check.py block 240 lean -o VerifiedBlock.olean VerifiedBlock.lean
python3 -B check.py proof 600 leanexport VerifiedBlock -- W03Block8.block8 W03Block8.interval_sound W03Block8.generated_by_api_witness
python3 -B inspect_export.py proof.log
python3 -B check.py independent 600 con-ron --verified --jobs=1 proof.log
python3 -B check.py kernel 600 leanchecker --from-export proof.log
```

The three roots must have type and proof-body IDs. The inventoried axioms were `propext`, `Classical.choice` and `Quot.sound`. In this edition’s Darwin replay the stream contained 265,501,630 bytes and had SHA-256 `2e8e74c87dcc2943002e6b4d9b6f89918a715c2fbfacdb7784e72b4b66ed59ab`. Verified con-ron reported 42,297 declarations and stock Lean accepted. Keep the new stream’s actual digest and both logs. The bytes include transitive library declarations. [Proof inventory](../receipts/block-eight-inventory.json) · [Terminal outputs](../receipts/modulus-eight/)

