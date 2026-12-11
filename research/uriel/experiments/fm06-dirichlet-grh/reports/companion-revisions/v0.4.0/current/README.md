# A Sharp Conditional Bound for Prime Generation of Multiplicative Groups

## Source and evidence package, version 0.4.0

Justin Candler / Nous Enterprises LLC. Research edition dated 10 December 2026.

The principal manuscript proves, by a conventional computer-assisted argument under its precise Dirichlet nonvanishing hypothesis, that

\[
G(m)\le \frac{2(\log m)^2}{(\log 3)^2}\qquad(m\ge3),
\]

with equality exactly at 3. Here `G(m)` is the least cutoff at which the primes coprime to `m` generate the unit group modulo `m`. The main new work is the complete classical argument for the twelve middle intervals and its directed numerical certificates. The complete new implication has not yet been implemented as a Lean proof.

This archive also contains the updated certification and synthesis companions, the unchanged statistical study at version 0.3.0, and the prior Miller-cutoff/exporter correction material needed to understand their relationship. Those parts retain their own versions and evidence scopes. Their presence does not assert a new experiment, a new deposit, a proof of GRH, or external human peer review.

## Read the manuscripts

| Material | Location |
|---|---|
| Sharp-bound manuscript, v0.4.0 | `paper/pdf/FM06_W09_Sharp_Bound_v0.4.0.pdf` |
| Editable main manuscript | `paper/source/w09.tex` and its adjacent inputs |
| Certification companion, v0.4.0 | `companions/w14/pdf/FM06_W14_Certified_Computation_v0.4.0.pdf` |
| Research synthesis, v0.4.0 | `companions/synthesis/pdf/FM06_Research_Synthesis_v0.4.0.pdf` |
| Statistical study, unchanged v0.3.0 | `w0810/pdf/FM06_W08_W10_Statistical_Obstructions_v0.3.0.pdf` |
| Current scientific review | `review/RESOLUTION-REVIEW.md` |
| Detailed analytic and numerical reviews | `analytic/ANALYTIC-CLOSURE.md`, `numerical/NUMERICAL-REVIEW.md`, `numerical/CLASSICAL-REDTEAM.md` |
| Prior scientific/editorial reviews | `prior-review/` |
| Exact Miller-cutoff and exporter revisions | `correction_material/` |

Historical PDFs and source under `w0810/baseline/v0.2.0/` are preserved inputs. They do not replace the current manuscripts above. Likewise, the earlier reviews describe their original editions; the current review and manuscript state the new sharp-bound result and its remaining formal boundary.

## What the verification establishes

The package retains several distinct kinds of evidence.

1. **Classical mathematical proof.** The principal zeta comparison, own-character Hadamard normalization, zero and gamma estimates, complete prime-power decomposition, conductor saving, and uniform closed-cell transfer are written in the main paper and `analytic/`. The nonvanishing hypothesis is retained throughout.
2. **Directed computation.** `numerical/` encloses the required real quantities using 256-bit dyadic endpoints, integer arithmetic, and explicit elementary remainders. Its twelve certificates contain all 2,728 prime-cost rows and 24 strict parity margins. A separate Arb route corroborates the retained enclosures.
3. **Integer kernel/replay gate.** `formal/lean/` proves 72 scalar facts: twelve counts, twelve threshold sums, 24 strict comparisons, and 24 gap equalities. The actual 1,368,017-byte exported proof has 192 declarations and no axiom declarations. Stock Lean and verified con-ron accepted the same bytes.
4. **Real finite-algebra kernel/replay gate.** Five generic real threshold and conductor-aggregation roots have a separate 32,240,156-byte export, accepted by both checkers. The 7,484 declaration records include exactly `propext`, `Classical.choice`, and `Quot.sound` as axiom declarations. The theorem types retain the needed set, cardinality, enclosure, saving, and analytic hypotheses.

Neither small gate proves primality or completeness of the numerical prime lists, the transcendental enclosure interpretations, or the full implication from the nonvanishing hypothesis to `MiddlePremises`. The accepted global Lean composition still takes that conjunction and the precise nonvanishing predicate as arguments. Its complete replacement by new formal field proofs remains a separate construction.

The million-domain replay attempts have their own receipts under `replay/million/`. Consult their actual terminal outcomes and the current review. A timeout, partial progress, an executable hash, or acceptance of either small gate does not establish acceptance of the million-domain or ten-million-domain aggregate. The large stream and checker executables are not included in this portable archive.

## Package integrity and curation

From the extracted archive root:

```sh
python3 packaging/build_bundle.py verify-directory .
```

Alternatively, use `sha256sum -c SHA256SUMS`. The top-level manifest covers every payload file and `CURATION-INVENTORY.json`; it excludes only itself. The inventory lists exact names, sizes, hashes, source groups, and documented omissions. ZIP verification also checks every filename, the complete member set, all payload hashes, and every member's CRC. The external `*.zip.verification.json` receipt records the final archive hash without creating a self-referential manifest.

Historical manifests remain unchanged inside their original packets. They describe their original scopes and should not be treated as new release-wide manifests. The unchanged `w0810/SHA256SUMS` is separately checked when this archive is built; none of its covered files may be omitted.

The archive includes all new analytic/numerical sources and evidence, the new formal source and small compiled objects, both compressed new proof streams, all accepted-input extracts, current manuscript sources and PDFs, companion evidence/status reviews, the full statistical baseline and reruns, and the relevant earlier corrections. It excludes installed Python packages, runtime/toolchain caches, native executables, raw duplicates of the two compressed new proof streams, the million-domain stream, large discovery-tree dumps, and private governance/editing machinery. Exact input and evidence paths are preserved within each packet.

## Dependencies and version pins

| Task | Required dependency |
|---|---|
| Integrity, exact certificate checking/generation, interface binding | Python 3.10+ standard library |
| Independent special-function and phase calculations | `python-flint==0.9.0` |
| Symbolic algebra check | `sympy==1.14.0` |
| New Lean gates and supplied proof replay | Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Five real aggregation roots | Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679` with that Lean toolchain |
| Proof decompression | Zstandard CLI (`zstd`); decompressed hashes determine the exact content |
| Optional million-stream recovery helper | Python 3.11+; network access for missing archive parts and sufficient separate working storage |
| Statistical censuses | C++17 compiler and Python; recorded reruns used GCC 14.2.0 and Python 3.12.16 |
| PDF builds | TeX Live with the packages listed below |

The compiler and checker binary hashes used for the new gates are in `environment/tool-hashes.json`. For direct replay of an exported stream, the Mathlib source tree is not needed; the matching external checkers and Lean runtime are needed. Compilation of the real lemmas additionally needs the pinned Mathlib dependencies.

**Toolchain distinction:** `sources/lean-toolchain` is the unchanged current research-repository snapshot and names Lean 4.36.0. It is provenance, not the build instruction for the new 4.35.0 gates. Use the explicit gate pins above. The separate exporter experiment also has its own 4.36.0/7 December nightly pins; follow that packet's records for that experiment.

All third-party executables and dependency caches must be supplied separately. Their absence from this archive does not remove a mathematical premise. Attribution and exact upstream license sources for the included Lean/Mathlib declarations and con-ron provenance excerpts are in `packaging/THIRD_PARTY.md`; correction packets retain their original licenses.

## Preserve the frozen copy before rerunning

Several original scripts write receipts beside their own source. Run them in a second extraction or a disposable copy. For example, after verifying the untouched archive root:

```sh
FM06_BUNDLE=$(pwd)
FM06_WORK=$(mktemp -d)
cp -a "$FM06_BUNDLE"/. "$FM06_WORK"/
cd "$FM06_WORK"
mkdir reproduction
```

These commands are instructions for a new run; they do not describe additional runs performed for this edition. Keep the first extraction unchanged. Use fresh output directories for the statistical and correction runners, which enforce that requirement where documented.

## Reproduce the directed numerical argument

From the disposable bundle root:

```sh
python3 -B numerical/checks/check_certificate.py numerical/directed-integer-certificate --output reproduction/exact-reference.json
python3 -B numerical/checks/certify_middle.py --output reproduction/new-certificate
python3 -B numerical/checks/check_certificate.py reproduction/new-certificate --output reproduction/exact-regenerated.json
python3 -B analytic/check_certificate_binding.py
python3 -B formal/audit_interfaces.py
```

The binding checks use only the bundled `accepted-inputs/`, exact numerical inputs and certificate files. They do not require the older workspace. They independently reconcile the literal twelve-field source interface, cutoff floors, complete prime lists, primorial budgets, thresholds and strict rational margins. They do not establish the special-function algorithms by themselves.

For the independent numerical route and symbolic check, use an isolated environment:

```sh
python3 -m venv reproduction/venv
. reproduction/venv/bin/activate
python3 -m pip install python-flint==0.9.0 sympy==1.14.0
python3 -B numerical/checks/check_phase_domains.py > reproduction/phase-audit.log
python3 -B numerical/checks/crosscheck_arb.py numerical/directed-integer-certificate --output reproduction/arb-reference.json
python3 -B numerical/checks/crosscheck_arb.py reproduction/new-certificate --output reproduction/arb-regenerated.json
python3 -B analytic/check_algebra.py
```

The phase command tests the two archived counterexamples at 256 and 384 bits. The Arb enclosure comparison uses 384 bits. The symbolic check covers eleven algebraic identities; it is not a complex-analysis proof. The retained `independent_middle.py` is an older mpmath route, not a dependency of the new directed certificate.

## Replay the two supplied small proof streams

Set `FM06_LEAN_BIN` to the absolute `bin` directory of the matching Lean 4.35.0 runtime containing `leanchecker` and `con-ron`. Use a Linux/POSIX environment for the supplied bounded runner and its `/proc` resource sampling.

```sh
FM06_LEAN_BIN=/absolute/path/to/lean-4.35.0-linux/bin
for fm06_gate in core-integer threshold-envelope; do
  zstd -d -c "replay/$fm06_gate/proof.ndjson.zst" > "reproduction/$fm06_gate.ndjson"
  FM06_GATE_SHA=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["sha256"])' "replay/$fm06_gate/inventory.json")
  python3 -B replay/run_bounded_checker.py --proof "reproduction/$fm06_gate.ndjson" --sha256 "$FM06_GATE_SHA" --output "reproduction/$fm06_gate-stock" --checker "$FM06_LEAN_BIN/leanchecker" --kind stock --timeout 300
  python3 -B replay/run_bounded_checker.py --proof "reproduction/$fm06_gate.ndjson" --sha256 "$FM06_GATE_SHA" --output "reproduction/$fm06_gate-con-ron" --checker "$FM06_LEAN_BIN/con-ron" --kind con-ron --jobs 2 --timeout 300
done
```

The runner checks the uncompressed stream identity before and after execution and retains command, exit, resource and progress receipts. The timeout is an execution guard, not a prediction of runtime. Inspect both the terminal receipt and the affirmative checker output. The proof identities are:

| Gate | Uncompressed SHA-256 |
|---|---|
| Integer certificate | `ff1c37ef03e887ade181d0b606bcb43f89f9158352399397dfd80fc022a41173` |
| Five real aggregation roots | `99bafd9e687523b3cfb96b3185eee0b46fc3a7a94c34b13f767d4f87f9f002a9` |

### Optional recovery of the separate million-domain export

`replay/recover_million.py` uses the exact four-part Git URLs and SHA-256 values in `replay/million/PINNED-SOURCES.json` and `archive-custody.json`. It downloads about 226 MB and extracts the 1,332,467,933-byte stream into a separate directory; its fresh-download path requires about 1.7 GB of free storage. An existing exact `million-proof.ndjson` is hashed and reused. The retained execution verified that reuse route; this edition did not redownload the archive solely to retest the new helper.

```sh
python3 -B replay/recover_million.py --output /absolute/path/to/million-work
python3 -B replay/inventory_selected_root.py \
  --proof /absolute/path/to/million-work/million-proof.ndjson \
  --root FM06.OddScale.B1000000Y167.completeOdd \
  --sha256 8cee3b90768ba2d3e32904e2b2177c442416e427620f8fd68d265a8d6b791f1d \
  --output reproduction/million-inventory.json
```

Recovery and root inventory establish byte custody, declarations and an actual supplied proof value. They do not establish checker acceptance. Keep this large optional work outside the portable bundle; terminal checker outcomes remain those in the separate receipts.

## Rebuild the new Lean sources

For the core-only integer gate, from the disposable bundle root:

```sh
python3 -B formal/generate_integer_gate.py --certificates numerical/directed-integer-certificate
python3 -B formal/compile_integer_gate.py --lean "$FM06_LEAN_BIN/lean"
```

The generator writes the twelve modules, common definitions and aggregate, with certificate provenance. The compiler records all fourteen results and axiom readbacks. `formal/README.md` gives the selected aggregate root and fresh export command. Replaying the supplied bytes and rebuilding a new export are distinct operations; record the new export's hash rather than presuming bitwise identity.

For the real lemmas, obtain a normal Mathlib checkout at the exact commit above with its pinned dependencies, and set `FM06_MATHLIB` to its absolute path. Put the matching Lean/Lake tools on `PATH`. The actual imports are `Mathlib.Algebra.Order.BigOperators.Group.Finset` and `Mathlib.Basic.Real.Basic`.

```sh
FM06_MATHLIB=/absolute/path/to/pinned/mathlib4
export PATH="$FM06_LEAN_BIN:$PATH"
cp formal/mathlib/W09ThresholdEnvelope.lean "$FM06_MATHLIB/W09ThresholdEnvelope.lean"
cd "$FM06_MATHLIB"
lake exe cache get Mathlib/Algebra/Order/BigOperators/Group/Finset.lean Mathlib/Basic/Real/Basic.lean
lake env lean -o .lake/build/lib/lean/W09ThresholdEnvelope.olean W09ThresholdEnvelope.lean
lake env leanexport W09ThresholdEnvelope -- \
  FM06.W09.ThresholdEnvelope.sum_le_threshold \
  FM06.W09.ThresholdEnvelope.sum_le_threshold_of_upper \
  FM06.W09.ThresholdEnvelope.no_obstruction_of_strict_threshold \
  FM06.W09.ThresholdEnvelope.conductor_defect_le_union \
  FM06.W09.ThresholdEnvelope.conductor_defect_le_threshold \
  > "$FM06_WORK/reproduction/threshold-envelope-new.ndjson"
cd "$FM06_WORK"
```

Keep the generated `.olean.private`, `.olean.server` and `.ir` sidecars with their objects; stripping the server sidecar prevented loading in the recorded runtime. The sandbox-specific source/cache recovery helpers in `formal/` document the original restricted-environment recovery. They are not necessary for a normal pinned Lake checkout, and their `/tmp/fm06-sharp-bound-runtime` paths should not be assumed to exist on another machine.

The complete earlier finite, analytic and global Lean dependency trees are external dependencies. `accepted-inputs/` preserves the selected exact sources, statements and receipts, not those entire trees. Their public source pin is `c5ae4447953ae134066a84fc8ae36ff696061cf8`; original workflow/source/artifact identities are retained. Rebuilding them requires the corresponding full pinned checkout and original workflow dependencies. This package does not claim that selected readbacks alone rebuild a ten-million proof.

## Reproduce the companions and preserved statistical study

The current companion preservation/status checks need only the bundled baseline extracts and shared replay receipts:

```sh
python3 -B companions/w14/checks/check_status.py
python3 -B companions/synthesis/checks/check_status.py
```

The statistical packet is unchanged. Its own README explains all endpoints, character versus conductor counts, population overlap, retrospective reruns and post-outcome exploratory subgroup checks. From the disposable bundle root:

```sh
cd w0810
python3 -B checks/replay_review.py --output verification/new-replay --alternate-wheel
python3 -B checks/review_statistics.py --output verification/new-exact --small-census verification/new-replay/small/census-summary.csv
python3 -B checks/replay_legacy_transport.py --output verification/new-legacy
cd ..
```

These are bounded census/review programs, not a new prospective experiment. Their fixed resource guards and archived observations are described in `w0810/README.md`. The full frozen v0.2.0 baseline, historical transport source, original outcomes and fresh v0.3.0 verification files are retained. Do not run a historical script that writes relative outputs inside the untouched baseline.

For the correction packets, the portable entry points from the disposable root include:

```sh
python3 -B correction_material/exporter-fidelity/reproduce.py
cd correction_material/miller-cutoffs
python3 -B run_audits.py --output verification-rerun
cd ../..
```

The exporter packet's historical README uses the older path `manuscript/evidence/exporter-fidelity/`; the equivalent bundled path is `correction_material/exporter-fidelity/`. Its `reproduce.py` resolves its own adjacent inputs correctly. The older `recheck.py` retains historical `replay/` and `submission/` assumptions and is not the portable entry point. Exporter kernel replay and regeneration use that packet's own pinned Lean 4.36.0 and Mathlib versions, supplied through `--lean-bin` and `--math-project`; they must not silently use the sharp-bound gates' 4.35.0 environment. The binder and Miller READMEs retain the distinction between their working revisions and earlier deposited editions.

## Build the PDFs

The source and existing figure/table PDFs suffice. Install a normal TeX Live distribution with Latin Modern, amsmath/amssymb/amsthm, mathtools, booktabs, tabularx, longtable, array, geometry, microtype, graphicx, xcolor, fancyhdr, xurl, hyperref and caption. The portable main helper runs three passes with shell escape disabled and writes into a new output location:

```sh
python3 -B paper/build_manuscript.py --output reproduction/paper-build
```

For the companions, run `pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error` three times in `companions/w14/source/` with `w14.tex`, and in `companions/synthesis/source/` with `synthesis.tex`. The unchanged statistical packet also supplies `w0810/build.sh`. Matplotlib is needed only to regenerate its figures; included figures already support a TeX build. The retained companion build helpers record task-specific TeX format/font-map paths; a normal TeX installation should use the ordinary commands instead. Different engine/font versions or metadata can change PDF bytes without changing the mathematical source.

## Rebuild or verify this archive

The bundle builder uses only Python's standard library. It writes directly into one ZIP, hashes each source again while writing, refuses changing source bytes, and verifies the finished archive before giving it the final name. It also verifies the unchanged statistical manifest. It refuses to overwrite an existing archive or to seal a review with the unresolved million-status placeholder.

From an extracted bundle, these commands require no old workspace or sibling revision directory:

```sh
python3 packaging/build_bundle.py plan
python3 packaging/build_bundle.py build --output ../FM06_W09_Sharp_Bound_v0.4.0_Source_and_Evidence.zip
python3 packaging/build_bundle.py verify ../FM06_W09_Sharp_Bound_v0.4.0_Source_and_Evidence.zip
```

Use a new output location if the named archive already exists. The original research-workspace layout is also supported through the explicit curation mappings. The archive's creation timestamp and original curation provenance mean a later rebuild need not have the identical ZIP hash; its payload manifest establishes the exact enclosed files. The final verification receipt describes package integrity, not a new scientific or checker verdict.
