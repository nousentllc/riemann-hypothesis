# Build and axiom closure receipts

Date: 30 November 2026. These results are local verification evidence, not a claim that the full GRH-discharge chain has been reproduced.

## Conditional baseline

The pinned `lake build LLS.Bach2.Main2 Miller.Test` completed successfully. Initial over-concurrency was stopped; a 900-second two-thread attempt timed out, and its continuation completed in 439.041 wall seconds / 722.182 measured core seconds. The command reports 18,520 build jobs, including cached dependencies; this is not 18,520 freshly proved theorems. Original logs and partial-attempt receipts remain intact. Source files and root toolchain/manifest pins were preserved.

Lean printed the exact final types and proofs in `logs/final-types-axioms.log`. Each of `LLS.bach2_of_GRH`, `LLS.leastNonresidue2_of_GRH`, and `LLS.miller2_of_GRH` retains the explicit `Erdos985.DirichletLNonvanishingRightOfHalf` premise. Each closure is exactly:

- `propext`, `Classical.choice`, `Quot.sound`;
- `LLS.chunk2_ok_i._native.native_decide.ax_1_1` for every integer i=0,...,14;
- no other axioms and no `sorryAx` in the printed closures.

`LLS.Check.checkChunk_sound`, the Miller executable equivalence, the new all-input and cutoff wrappers, and the certificate interface have only the standard three axioms. The composed GRH adapter inherits the 15 native axioms. `evidence/axiom-closure.json` records all 15 inspected target inventories and hashes their printed receipts.

## Exported proof checks

| Export target | Export bytes | con-ron verified mode | Lean export replay |
|---|---:|---|---|
| Core certificates | 839567 | Accepted / 404 declarations | passed |
| All-natural adapter | 161972551 | Accepted / 28573 declarations | passed |
| Supplied/exact cutoff | 82752599 | Accepted / 18566 declarations | passed |
| LLS conditional finals | 598805484 | Declined: native axiom | passed |
| Certificate interface | 598666453 | Accepted / 73276 declarations | passed |

The LLS native baseline was accepted by Lean's export replay, which checks the proof relative to its declared axioms. `con-ron --verified` explicitly declined at the first custom native axiom, `LLS.chunk2_ok_0._native.native_decide.ax_1_1`, fold position 72968, exit code 2. The generic runner labels nonzero exits as failed; the checker output distinguishes **declined** from a rejected proof. Its verified mode was not weakened to obtain a green result. This is concrete evidence of the trust-boundary distinction, not a mathematical counterexample.

The certificate-interface export is a DIFFERENT statement: its `FiniteCertificates` premise explicitly supplies all 15 original checker propositions. Its independent acceptance verifies the surrounding conditional argument, not those 15 computations. Instantiating this interface with the original native certificates would restore their trust boundary. The full baseline native axiom delta remains zero. The tiny core certificates, by contrast, were actually proved by kernel reduction, but only for q=3,5,6.

The all-natural adapter and supplied/exact-cutoff exports retain the Bach bound as a premise. They do not inherit the native axioms until instantiated from the LLS baseline. The exact-floor specification is not a verified implementation of the Python rational logarithm routine. These distinct statement scopes must be retained in any future citation.

The original experiments serialized their proof exports as NDJSON. `evidence/proof-exports.json` records byte counts, SHA-256 hashes, declaration counts where reported, and checker timing. The exporter identifies Lean 4.36.0 / commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. Checker binaries came from that verified distribution and are separately hashed. con-ron's log records its in-process Lean.Syntax modeling; no alternate pins or trusted-mode override was used. Comparator was not run.

## Unconditional wrapper: unresolved obligations

The wrapper's source, exact GRH-provider pin, Main theorem declaration, proposition definition, Mathlib/toolchain configuration and cache notes were read. The provider is community RH 507a75d91d131d627b380df4e32f6e9fb21dd067. Its original cache documentation describes 99,269,509,951 extracted bytes for the legacy proof archive and distinguishes version-specific caches from independent rebuilding. The current host has about 16 GiB free after setup; a complete independent source build is not feasible within that space. A smaller compressed download or a matching cache receipt would not establish independent proof acceptance. No legacy cache from another toolchain was substituted.

Still required: provision adequate authorized local resources; build the exact provider and class-number import required by the unmodified wrapper; build its LLS imports; inspect the actual GRH-discharged Bach/nonresidue/Miller types and axiom cones; export and compare exact statements; perform the independent checks and report any native-axiom decline. The class-number import is present because the same wrapper includes additional LLS results, even though the three Bach2 conclusions themselves do not mathematically require it. A future minimized wrapper is a separately labeled adaptation, not a reproduction of the original file.

## Resource interpretation

The pinned host was Darwin arm64, 24 GiB RAM, 8 CPUs. Two Lean threads were used for the resumed builds. Official pinned Mathlib cache artifacts were used; no clean Linux or all-Mathlib-from-source claim is made. Engineering runs overlapped, so their wall/core timings are not a matched-compute comparison. Timeout/killed-process CPU measurements are lower bounds, as labeled in each JSON receipt.
