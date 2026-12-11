# W09 formal connection and exact integer gates

Date: 10 December 2026 (America/Detroit). Research source pin: `c5ae4447953ae134066a84fc8ae36ff696061cf8`.

This package adds actual Lean proofs for two bounded parts of the twelve-cell argument. It does **not** contain a term of type

```lean
Erdos985.DirichletLNonvanishingRightOfHalf →
  FM06.W09.Global.MiddlePremises
```

That distinction is the controlling scope of this package.

## Accepted additions

### Exact integer gate

`lean/W09IntegerCertificate.lean` combines twelve cell proofs. Each cell imports only `Init` through the common module and uses ordinary `decide`. The aggregate theorem is:

```lean
FM06.W09.IntegerCertificate.allCellsValid
```

The checked propositions cover:

- All 2,728 supplied cost rows and the twelve row counts.
- The twelve exact threshold aggregates `k * threshold + sum(max(0, cost - threshold))`.
- Twenty-four strict integer comparisons, one per cell and parity.
- Twenty-four equalities between the recorded aggregate, positive gap and lower numerator.

All inputs share scale `10^12`. Every cell theorem and the aggregate have an empty axiom list. The scale is also proved positive by ordinary `decide`.

This proves finite arithmetic for the supplied literal numbers. It does not prove that the row labels are prime, that their universe is complete, that a real analytic quantity lies in an interval, or that an obstruction satisfies the required cardinality bound.

All fourteen modules compiled in 6.44 seconds in this environment; the measured peak resident set was 541,432 KiB. The aggregate exported proof stream has SHA256 `ff1c37ef03e887ade181d0b606bcb43f89f9158352399397dfd80fc022a41173` and was accepted by both stock `leanchecker --from-export` and `con-ron --verified`. Their exact commands and receipts reside in `../replay/core-integer/`. The proof-byte replay has the same bounded scope as the theorem.

### General real aggregation lemmas

`mathlib/W09ThresholdEnvelope.lean` proves five theorems:

| Theorem in `FM06.W09.ThresholdEnvelope` | Content |
|---|---|
| `sum_le_threshold` | Any subset of at most `k` entries is bounded by a nonnegative threshold and all positive excesses in its finite containing set. |
| `sum_le_threshold_of_upper` | Pointwise upper costs may replace the actual costs before aggregation. |
| `no_obstruction_of_strict_threshold` | An explicit analytic lower bound contradicts a strict finite envelope. |
| `conductor_defect_le_union` | A supplied conductor-saving inequality combines the two disjoint cost sets into their union. |
| `conductor_defect_le_threshold` | Composes the conductor-saving algebra and finite threshold bound. |

The five roots compiled in 1.09 seconds with measured peak resident set 965,164 KiB. Their axiom lists contain exactly `propext`, `Classical.choice`, and `Quot.sound`. There is no `sorry`, `native_decide`, new axiom, GRH provider, or assumed middle-cell conclusion in these proofs. Pointwise real bounds, the finite-set inclusion and cardinality bound, and the analytic lower inequality remain explicit hypotheses.

All five roots were exported together and independently accepted by both stock `leanchecker --from-export` and `con-ron --verified`. The shared 32,240,156-byte stream has SHA256 `99bafd9e687523b3cfb96b3185eee0b46fc3a7a94c34b13f767d4f87f9f002a9`; its inventory includes each intended theorem with both a type and a proof value. Stock replay took 4.06 seconds; `con-ron` verified 7,484 declarations in 1.79 seconds. The three standard axioms are explicit in the exported inventory. Exact receipts are in `../replay/threshold-envelope/`.

The source imports `Mathlib.Algebra.Order.BigOperators.Group.Finset` and `Mathlib.Basic.Real.Basic`. The recovered cache closure included the deprecated `Mathlib.Data.Real.Basic` forwarding module as one harmless extra module.

## Reproduce the integer gate

Use Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The compiler SHA256 used here is `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38`.

From this directory:

```sh
python generate_integer_gate.py --certificates ../numerical/directed-integer-certificate
python compile_integer_gate.py --lean /absolute/path/to/lean
python audit_interfaces.py
```

The first command binds every generated cell source to the SHA256 of its certificate input. The second compiles sequentially and records exact source/output hashes, commands, axiom readbacks and resources. The third compares the twelve exact endpoints, cutoffs and smoothing strings with the preserved accepted global interface under `../accepted-inputs/w09/evidence/accepted-c5ae/`. Its paths resolve from the script's location, so no earlier manuscript directory or fixed working directory is required.

To rerun both source/certificate binding checks without Lean, run these commands from the extracted bundle root:

```sh
python formal/audit_interfaces.py
python analytic/check_certificate_binding.py
```

Both commands use only the Python standard library and the included `accepted-inputs/` and `numerical/` directories. They write receipts beside their scripts. The original receipts from before the input-path change remain under each directory's `provenance-history/`; `accepted-inputs/PRESERVATION.json` binds the copied inputs to their prior hashes and public source provenance.

For a fresh exported gate, add `build/` to `LEAN_PATH`, put the matching runtime's `bin/` first in `PATH`, then run:

```sh
leanexport W09IntegerCertificate -- FM06.W09.IntegerCertificate.allCellsValid > proof.ndjson
leanchecker --from-export proof.ndjson
con-ron --verified --jobs=2 proof.ndjson
```

Each checker must consume the same hashed proof bytes. Record its terminal exit code and explicit acceptance output. A source hash, theorem inventory, or successful export alone is not a replay verdict.

## Reproduce the real bridge

Use Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679` with the same Lean runtime. Obtain the dependency cache for the two imports, compile `mathlib/W09ThresholdEnvelope.lean`, and retain the five axiom readbacks. The exact local commands are in `mathlib-bridge-kernel-receipt.json`; the temporary environment's search paths are in `mathlib-environment.json`.

The auxiliary recovery scripts and their JSON records document the restricted environment used here. Only the two-import closure was downloaded: 917 cache modules, with exact archive hashes recorded in `mathlib-cache-unpack.json`. The official source parser and cache hash calculation produced `mathlib-closure-sources.json`. The temporary environment retained about 720 MB after removing unrelated downloaded source and unused build outputs. Runtime and cache paths are local dependencies, not part of the mathematical claim.

## Proof boundary

Read `FORMAL-CLOSURE-REVIEW.md` alongside `../analytic/ANALYTIC-CLOSURE.md` and `../numerical/NUMERICAL-REVIEW.md`. The first describes the remaining Lean construction; the latter two provide the new classical derivation and directed numerical verification. The classical argument, integer proof-byte replay, real algebra proofs and complete formal theorem are distinct assurance statements.
