# What the two proof roots assert

These challenges expose the unit subgroup bound and the odd-composite strong-witness bound using Mathlib imports only. Read `BoundStatements.lean` first. `ClosedChallenge.lean` specifies the two conclusion types. `ConditionalChallenge.lean` adds the explicit Dirichlet nonvanishing hypothesis. The challenge theorems deliberately use proof holes so that a proposed solution can be judged against specifications written independently of its proofs. An acceptance claim requires positive evidence about the solution.

The canonical lower-level names are retained because the pinned comparator follows elaborated constants by name and checks their definitions. No file imported by the closed challenge imports LLS, Ankeny, Miller, the provider, or the finite checker. `ReaderBounds.lean` gives independent mathematical formulations with natural witnesses and integer cutoffs. It also relates the small-unit generation statement to the subgroup bound. The experimental scanner's analytic-budget disjunction remains an intermediate sufficient condition. The end statements contain no such disjunction.

## Build and replay

Use Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and the dependencies in its manifest. Set `FM06_LEAN_BIN` and `FM06_MATHLIB_PACKAGES` to the pinned binary directory and the parent directory containing Mathlib and its built packages. Use a fresh copy of this folder. Every imported research object should be excluded from the challenge build path. The Python driver constructs a restricted Lean import path for that purpose.

```sh
python3 -B challenge_env.py
python3 -B check_reader.py
```

The original two-root export was seeded with just the Bach and Miller declarations. A strict Lake preflight requested all 26 auxiliary primitive names and stopped at `String.mk`. The recorded inventory also lacks `Nat.xor`. For a Linux diagnostic of that precise original stream use `python3 -B compare_full_file.py /path/to/three-axiom.ndjson`. For a new end-to-end Lake comparison, regenerate a separate solution export with every primitive explicitly seeded as described below. Each input has its own hash and checker disposition.

The bounded-memory comparison extracts a subset of original records. Its C++ filter is a locator, not a checker. The output preserves the serialized bytes, expression identifiers, names, declarations and order of every retained record. The pinned Lake function `Lake.Check.compareAt` then compares the named types, the three permitted axiom types, the 24 available primitive declarations and the recursively referenced constant definitions and values. It is the statement-comparison function used by `lake comparator`. The filtered environment omits proof-only dependency declarations. Full-kernel acceptance must come from the separately identified complete stream. A projection must never be represented as an independently checked proof of the two roots.

```sh
c++ -std=c++20 -O3 select_records.cc -o select_records
./select_records ClosedChallenge.ndjson < three-axiom.ndjson > closed-scope.ndjson
```

Use `project_archived_stream.py` for the private archive representation preserved by this research. It computes the SHA-256 across every reconstructed byte, streams those same bytes through the locator, and records the subset digest and full identity. Its recovery directory holds the archived decoder and the reference reordering implementation. A reader with the plain full stream can reproduce the selection without the private encoding.

The first two negative controls deliberately change an expression in the challenge. One makes Bach's upper bound strict. The other includes the final excluded squaring round in Miller's strong test. They are compared against the same unchanged solution records. Their logs identify which reachable definition Lake found to differ.

Levent Alpöge supplied the formal Dirichlet nonvanishing provider used here through the community port. The upstream LLS, Ankeny and Miller developments supply the conditional reductions. The FM-06 work contributes the finite certificates, explicit composition, and verification evidence. Cinna Davis shared her own related Git finding with the investigator.

To build the conditional solution export, set `FM06_SOLUTION_LEAN_PATH` to the search path of the previously built `RemainingConsumers` module and its research dependencies, then run `python3 -B run_conditional.py`. These paths are used only to build the solution. The conditional proof is tested at the two specified roots with the kernel primitives explicitly supplied to the exporter. The original, differently selected conditional export retains its own identity and receipts.

After the archived selection run, execute `python3 -B minimize_scope.py`, `python3 -B inspect_roots.py`, `python3 -B run_comparison_stages.py --closed`, and `python3 -B run_comparison_stages.py --controls`. Minimization removes unused name, level and expression records. Each retained record still has its original bytes and position relative to the other retained records. The root inspection decodes the actual stored application of each finite theorem to the nonvanishing provider. The comparison uses the official Lake code for equality of the reachable declarations.


To repeat the full 26-primitive statement comparison, run `python3 -B run_supplement.py`. The script independently exports pinned Lean's `Init`. It checks every overlapping parsed declaration for equality and fills only missing names, with no replacement. The mathematical types have already been compared against the original records with no supplement. The supplemented experiment tests the separate primitive inventory.

For a fresh monolithic comparison on Linux, use the solution environment that contains `DischargedApplications` and run the following command. Restore the Mathlib-only challenge environment before invoking Lake. This produces a differently seeded proof export. Record its new byte count and digest even if its theorem types are unchanged.

```sh
leanexport DischargedApplications -- FM06.ProviderReplay.bach FM06.ProviderReplay.miller \
  Quot Quot.mk Quot.lift Quot.ind propext Quot.sound Classical.choice \
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor \
  Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String \
  String.mk Char optParam autoParam semiOutParam outParam > complete-primitives.ndjson
python3 -B compare_full_file.py --reexport complete-primitives.ndjson
```


## Arithmetic interpretation of the controls

Run `python3 -B run_comparison_stages.py --semantic-controls` and `python3 -B check_endpoints.py`. The strict Bach cutoff and the inclusive Miller round differ from the canonical syntax but have the same mathematical truth values on the stated domains. The separately exported Mathlib proofs establish both equivalences. Two further mutations change witness eligibility. Allowing nonunits admits residue two for the identity subgroup at modulus six, where the least eligible unit is five. Omitting Miller's last permitted round changes the result for base 14 at modulus 15. Each control was designed with the comparator output and the arithmetic interpretation recorded separately.

The bundled Lake package pins Mathlib and its transitive dependencies. In a fresh copy, `lake exe cache get` obtains the compiled Mathlib dependencies and `lake build FM06Reader` builds the challenge and its mathematical interpretation. The `sorry` warnings in the two named specification files are deliberate. The reader lemmas and arithmetic controls are separately proved and independently replayed. The package smoke test used the exact locally cached revisions and disposable Git metadata.

The additional command `python3 -B check_conditional_conron.py` sends the same full conditional solution export used by Lake to the independently implemented verifier. The receipt binds both the pre-check and post-check digest. The cloud comparison driver documents a separate optional full two-root comparison. A completed raw solution replay, a comparison of the mathematical types, and a combined challenge-and-solution replay have separate dispositions.

Two further controls restore the Dirichlet hypothesis to one closed target at a time. Run `python3 -B check_premises.py`. The expected diagnostic names the chosen final Bach or Miller theorem itself. This tests whether the final theorem signatures in the archive still carry a caller-supplied premise.

Local elapsed times include overlap with other reader and conditional checks. They measure these runs and do not establish a relative speed ranking between checkers. The cloud stock replay used its separate reserved guest.

## Concrete controls for the challenge statements

The total-reference interface is a separate elaboration experiment. Build Chapter 14's `UnlimitedCutoff.lean` and make its compiled directory and the pinned Ankeny/Miller libraries available on `LEAN_PATH`. Run `lean -j1 -o TotalBachInterface.olean TotalBachInterface.lean`. The two `#print axioms` lines check the bound identity and the total reference with an explicit Ankeny premise. Run `python3 -B validate_total_interface.py` on the archived run to reproduce the readback. The full export with the closed Bach proof applied is a separate open experiment.

Run `python3 -B compare_mutations.py` to compare the four one-change variants against the archived statement projection. Run `python3 -B check_instances.py` for the seven proof-bearing control theorems, their axiom closures and both export implementations. Run `python3 -B survey_half.py` to reproduce the integer-only search through one million. The Lean sources prove the Bach counterexamples at modulus three for coefficients 1 and 1/2, the failure without properness, the quarter-coefficient Miller counterexample at nine, the positive Bach instance and two positive Miller instances. The finite Miller half-coefficient search has its own empirical receipt. The experiment distinguishes a comparison mismatch, a proof of falsity on a specified input and a bounded numerical search.
