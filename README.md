# riemann-hypothesis

## Research guide

Reviewed 23 December 2026 · [study catalog](https://github.com/nousentllc/riemann-hypothesis/blob/5a018c680b0ba4dd592f790e849a9de9b51f4f41/STUDIES.md#L1-L15) · [edition and verification notes](https://github.com/nousentllc/riemann-hypothesis/blob/5a018c680b0ba4dd592f790e849a9de9b51f4f41/README.md#L3-L13)

### Manuscript and publication

Read [The Finite Proof and the Open Premise, v10](https://doi.org/10.5281/zenodo.25166916) for the 202-page edition. The [public bibliography](https://github.com/nousentllc/Reimann-Research-Index/blob/69bbc35b0b3ffc1cf0f6b20744d8aa3f310d7bc0/README.md#published-arithmetic-preprints) pairs Zenodo editions with Hexagon records.

### Findings and implications

The monograph distinguishes finite verification from a conditional global bound. Two later Hexagon listings cover separate questions in [Four Exceptional Moduli](https://hexagonmath.org/abs/2612.03722v1) and [Exact dyadic densities](https://hexagonmath.org/abs/2612.06173v1).

### Verification and Lean coverage

The [v10 verification note](https://github.com/nousentllc/riemann-hypothesis/blob/5a018c680b0ba4dd592f790e849a9de9b51f4f41/README.md#L9) records six checked theorems. It counts the 291 fallback comparisons separately.

### Negative results and counterexamples

The related [binder annotation study](https://hexagonmath.org/abs/2612.02101v1) shows why a checker can accept a term even when the export changes its annotations.

### Open questions

The v10 global bound still depends on twelve middle-range exclusions and an explicit nonvanishing premise. See the [edition notes](https://github.com/nousentllc/riemann-hypothesis/blob/5a018c680b0ba4dd592f790e849a9de9b51f4f41/README.md#L9-L11) for the scope of each claim.

### Versions and reproduction

This branch preserves v9. Use the [v10 source and evidence archive](https://zenodo.org/records/25166916/files/Finite-Proof-v10-Source-and-Evidence.zip?download=1) for the newer edition. The archive includes receipts and omits the full proof and challenge streams.

## Manuscripts and source preservation · 14 December 2026

**The Finite Proof and the Open Premise: From Dirichlet Nonvanishing to Verified Primality** · [Zenodo v10](https://doi.org/10.5281/zenodo.25166916) · 202 pages · 13 December 2026 · [all versions](https://doi.org/10.5281/zenodo.24862573)

[Read v10 (PDF)](https://zenodo.org/records/25166916/files/Finite-Proof-v10.pdf?download=1) · [TeX and compact evidence](https://zenodo.org/records/25166916/files/Finite-Proof-v10-Source-and-Evidence.zip?download=1)

The archived stock Lean and verified con-ron checks cover six theorems, three application results and three arithmetic results. The 291 fallback comparisons are a separate check. The sharper global bound still depends on twelve middle-range exclusions and an explicit Dirichlet nonvanishing premise. The compact archive contains verification receipts and omits the full proof and challenge streams. The v10 manuscript is licensed under CC BY 4.0. Component notices apply to the accompanying material.

The main branch preserves the earlier v9 monograph PDF and TeX. Additional authored research is on the separate `research/uriel` branch; follow immutable branch-specific links. This inventory covers the identified Nous research subtrees, not every imported upstream dependency or external paper.

[PDF and manuscript catalog](MANUSCRIPTS.md) · [Machine-readable inventory](manuscript_inventory_2026-12-13.json). This reconciliation updates custody and navigation; it does not report a fresh scientific or Lean verification.


[![checks](https://github.com/leanprover-community/riemann-hypothesis/actions/workflows/checks.yml/badge.svg)](https://github.com/leanprover-community/riemann-hypothesis/actions/workflows/checks.yml)

## Nous research in this fork

**11 December 2026 — previous edition, [Zenodo v9](https://doi.org/10.5281/zenodo.25104682), 192 pages.** V9 integrates the all-order computational census through 100 billion (24 strict records, maximum 167), the accepted finite generating-witness bound through ten million with strictness above three, and the conditional sharp global composition. Twelve middle-range exclusions and the precise Dirichlet nonvanishing proposition remain open premises; independent replay of the ten-million result remains open. The original three-theorem application export and historical verification scope are unchanged.

[192-page PDF](research/uriel/experiments/fm06-dirichlet-grh/reports/connected-edition-evidence-linked/The-Finite-Proof-and-the-Open-Premise-v9.pdf) · [Editable TeX](research/uriel/experiments/fm06-dirichlet-grh/reports/connected-edition-evidence-linked/The-Finite-Proof-and-the-Open-Premise-v9.tex) · [Source and reproduction ZIP](research/uriel/experiments/fm06-dirichlet-grh/reports/connected-edition-evidence-linked/The-Finite-Proof-and-the-Open-Premise-v9.zip) · [Checksums](research/uriel/experiments/fm06-dirichlet-grh/reports/connected-edition-evidence-linked/SHA256SUMS-v9) · [Release audit](research/uriel/experiments/fm06-dirichlet-grh/reports/connected-edition-evidence-linked/V9-RELEASE-CANDIDATE.md)

**W09 verification · 10 December 2026.** Lean accepted the literal composition of the actual full100 finite proof, the uniform tail, and the precise GRH-to-`LLSOutside` bridge. Its four global conclusions establish the sharp witness, equality at modulus three for that witness, strictness above three, and the sharp-coefficient equivalence. The remaining substantive arguments are `MiddlePremises` and the exact external Dirichlet GRH proposition. The global run completed in 9:04.96 with 11.45 GiB peak RSS; its seven named readbacks and cleanup passed.

The analytic continuation also passed: twelve modules and 32 named roots cover real-cutoff Perron, zero/gamma convergence and interchange, the paired formula, negative-point derivatives and factorization, and the exact normalized unpaired formula with both powered residue families summable. All named roots use only the three permitted standard axioms. The twelve middle exclusions and new independent replay remain open. The earlier two-root W09 replay retains its original scope; the million-domain replay remains incomplete.

[Explicit-formula study (PDF)](https://github.com/nousentllc/riemann-hypothesis/blob/c5ae4447953ae134066a84fc8ae36ff696061cf8/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/W09-Explicit-Formula-2026-12-10/FM06_W09_Explicit_Formula_2026-12-10.pdf) · [Editable TeX](https://github.com/nousentllc/riemann-hypothesis/blob/c5ae4447953ae134066a84fc8ae36ff696061cf8/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/W09-Explicit-Formula-2026-12-10/FM06_W09_Explicit_Formula_2026-12-10.tex) · [Exact restart checkpoint](https://github.com/nousentllc/riemann-hypothesis/blob/c5ae4447953ae134066a84fc8ae36ff696061cf8/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/W09-Explicit-Formula-2026-12-10/CHECKPOINT.md) · [Current ledger](https://github.com/nousentllc/riemann-hypothesis/blob/c5ae4447953ae134066a84fc8ae36ff696061cf8/research/uriel/experiments/fm06-dirichlet-grh/RESEARCH-LEDGER.md).

The [corrected W09 v0.2.1 working paper](https://github.com/nousentllc/riemann-hypothesis/blob/0854b7ccf9a9111b6943f57d755621e715acddcb/research/uriel/experiments/fm06-dirichlet-grh/reports/research-synthesis-v0.2.1-w09/README.md) remains 18 pages; the v8 monograph is preserved at 187 pages; the compiled v9 checkpoint has 192 pages. The new 11-page continuation report is a separate technical study. It preserves successful proof receipts, failed attempts, exact archives, resource measurements, and the remaining analytic/replay obligations.

[Accepted finite assembly](https://github.com/nousentllc/riemann-hypothesis/blob/0854b7ccf9a9111b6943f57d755621e715acddcb/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/Wave-B-2026-12-10/full100/RESULTS.md) · [Separate 27-cell preparation](https://github.com/nousentllc/riemann-hypothesis/blob/0854b7ccf9a9111b6943f57d755621e715acddcb/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/W09-27-Cell-Replication-v0.1.0/RESULTS.md) · [Middle proof roadmap](https://github.com/nousentllc/riemann-hypothesis/blob/0854b7ccf9a9111b6943f57d755621e715acddcb/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/W09-Continuation-2026-12-10/MIDDLE-ROADMAP.md).

**From Proof Architecture to Certified Knowledge · v0.1.0.** Overarching synthesis: 41 pages, 55 historical study entries, 62 references. Six original editorial files are archived and byte-verified, along with the expected manifest and custody record. The exact full source/PDF ZIP has been verified locally; remote binary and remaining source transfer are pending. [Archival checkpoint](https://github.com/nousentllc/riemann-hypothesis/tree/aca15dbb8d207028443a837ad77d77d334d02a88/research/uriel/portfolio/publication-archive/proof-architecture-synthesis/v0.1.0) · [Publication register](https://github.com/nousentllc/riemann-hypothesis/blob/aca15dbb8d207028443a837ad77d77d334d02a88/research/uriel/portfolio/publication-archive/proof-architecture-synthesis/v0.1.0/PUBLICATION-REGISTER.md). The existing Ramified Gram Fiber paper and FM-06 monograph remain unchanged.

**[Browse all published studies](STUDIES.md)** · **[Publication archive](https://github.com/nousentllc/riemann-hypothesis/tree/32babcca9df1b672cf013625156870bc6947020a/research/uriel/portfolio/publication-archive)** · [Research map and catalog](https://github.com/nousentllc/riemann-hypothesis/tree/research/uriel/research/uriel/portfolio) · [Latest ramified-fiber paper and ZIP](https://github.com/nousentllc/riemann-hypothesis/tree/248c8f4838155354c024a6224690245067edb102/research/uriel/experiments/ramified-unit-classification)

**The Finite Proof and the Open Premise · historical v9 scope, 192 pages.** Stock Lean and verified con-ron accepted the same 4.96 GB export containing the discharged Bach and Miller bounds and the all-input correctness proof for the terminating Lean Miller reference. All three applications use the three standard Lean axioms.

Bach’s explicit bounds and Miller’s primality test supply the mathematical setting. Sernau’s shorter development, based on Alpöge’s work, supplies the Dirichlet nonvanishing proof. The LLS, Ankeny and Miller projects supply the reductions. FM-06 replaced all fifteen native-computation dependencies in the pinned LLS finite reduction across 16,927 scheduled blocks. The completed Lean reference computes the exact logarithmic floor; the coefficient-2 unit-subgroup bound is distinct from parallel nonunit-allowed Miller witness results. Sutherland’s verification record supplies the shorter-proof benchmark, and Cinna Davis supplied the repository lead. Justin Candler directed the research and co-designed and implemented the experiments with AI assistance.

Formal Result 16.1 names the three Lean declarations. The revised ending explains how the finite certificates and Sernau’s nonvanishing proof combine, and the paper states the scope of the exact cutoff guarantee and the separate sharp-coefficient investigation.

**Preserved v8 edition.** [187-page PDF](https://github.com/nousentllc/riemann-hypothesis/blob/107a1194d4f48458a66340935fb889d03b13ab09/research/uriel/experiments/fm06-dirichlet-grh/reports/connected-edition-evidence-linked/The-Finite-Proof-and-the-Open-Premise-v8.pdf) · [Editable TeX](https://github.com/nousentllc/riemann-hypothesis/blob/107a1194d4f48458a66340935fb889d03b13ab09/research/uriel/experiments/fm06-dirichlet-grh/reports/connected-edition-evidence-linked/The-Finite-Proof-and-the-Open-Premise-v8.tex) · [Reproducibility ZIP](https://github.com/nousentllc/riemann-hypothesis/blob/107a1194d4f48458a66340935fb889d03b13ab09/research/uriel/experiments/fm06-dirichlet-grh/reports/connected-edition-evidence-linked/The-Finite-Proof-and-the-Open-Premise-v8.zip) · [Proof-route diagram](https://github.com/nousentllc/riemann-hypothesis/blob/107a1194d4f48458a66340935fb889d03b13ab09/research/uriel/experiments/fm06-dirichlet-grh/reports/connected-edition-evidence-linked/FM06-Proof-Routes-v6.pdf)

[FM-06 research overview, related work and chapter guide](https://github.com/nousentllc/riemann-hypothesis/blob/experiments/fm06-dirichlet-grh-public/research/uriel/experiments/fm06-dirichlet-grh/README.md) · [Post-Sernau supplement](https://github.com/nousentllc/riemann-hypothesis/tree/e332fa43826532542c509a6a81f90dd7d92e8fe6/research/uriel/experiments/fm06-dirichlet-grh/reports/supplements/post-sernau-dirichlet-grh)

**Joint Lean replay.** Source-built con-ron accepted 493,483 solution declarations in verified comparison mode and justified the three application theorems and the reference function declaration against a 15,990-record independent Mathlib challenge. Stock Lean replayed the same export on a 24 GiB Mac. [Code and checker receipts](https://github.com/nousentllc/riemann-hypothesis/blob/e332fa43826532542c509a6a81f90dd7d92e8fe6/research/uriel/experiments/fm06-dirichlet-grh/records/shorter-provider-replay/README.md)

[Zenodo archive (v7)](https://doi.org/10.5281/zenodo.24949703) · [alphaXiv archive](https://www.alphaxiv.org/abs/2612.finite-proof-open-premise-dirichlet-grh-consequences)

**Current FM-06 analytic research and evidence custody · v0.4.0 · 114 principal pages.** [Current manuscripts and sources](https://github.com/nousentllc/riemann-hypothesis/tree/98f602e8ea9b794c9b56e5c0a7c97cd22ea13036/research/uriel/experiments/fm06-dirichlet-grh/reports/companion-revisions/v0.4.0) · [Exact evidence vault](https://github.com/nousentllc/riemann-hypothesis/tree/98f602e8ea9b794c9b56e5c0a7c97cd22ea13036/research/uriel/experiments/fm06-dirichlet-grh/reports/companion-revisions/evidence-vault) · [Custody audit](https://github.com/nousentllc/riemann-hypothesis/tree/98f602e8ea9b794c9b56e5c0a7c97cd22ea13036/research/uriel/experiments/fm06-dirichlet-grh/reports/companion-revisions/evidence-vault/CUSTODY-AUDIT.md). Ten original archives (106,456,337 bytes total) are reconstructable exactly from 40 remote-verified parts (58,026,708 bytes stored, including the existing v0.3.0 base). The vault also retains the expiring Full100 workflow artifact and three specialist source/evidence packages. The 225,715,427-byte million-domain archive remains pinned separately; its later replay attempts remain incomplete. The weighted-budget continuation is a research candidate, not complete formal closure. The distinct [Work v0.3.1 author-review lineage](https://github.com/nousentllc/riemann-hypothesis/tree/24c6a91b96fd0150ce03f75ac2d1b83f759e38c1/research/uriel/experiments/fm06-dirichlet-grh/reports/companion-revisions/v0.3.1) is unchanged. Some older Project-only wrappers remain unverified; no new publication or mathematical acceptance is implied.

**Prior frozen companion review edition · v0.3.0 · 10 December 2026, 109 pages.** All four principal manuscripts (25, 30, 24 and 30 pages), the two specialist-note revisions, editable sources and supporting materials are preserved in Git: [current manuscripts and sources](https://github.com/nousentllc/riemann-hypothesis/tree/85bbf108749e38ef84c921d6edf3048528dcf0b7/research/uriel/experiments/fm06-dirichlet-grh/reports/companion-revisions/v0.3.0). The remote tree matches all 73 active file identities and all 25 binary archive segments. The complete [sealed evidence archive](https://github.com/nousentllc/riemann-hypothesis/tree/85bbf108749e38ef84c921d6edf3048528dcf0b7/research/uriel/experiments/fm06-dirichlet-grh/reports/companion-revisions/archives) reconstructs the original 34,984,034-byte ZIP (659 verified payload members; SHA-256 `1a79ab1d0db86fad102eecc60092d20d2ca8d2c6b6c64ca04a39c632a4cc9f98`). This remains an internal review edition, not a Zenodo release. [Clean monograph directory](https://github.com/nousentllc/riemann-hypothesis/tree/85bbf108749e38ef84c921d6edf3048528dcf0b7/research/uriel/experiments/fm06-dirichlet-grh/reports/connected-edition-evidence-linked) · [Immutable historical custody index](https://github.com/nousentllc/riemann-hypothesis/blob/85bbf108749e38ef84c921d6edf3048528dcf0b7/research/uriel/experiments/fm06-dirichlet-grh/reports/Legacy%20Reports/MONOGRAPH-V4-V7-CUSTODY.md).

**Historical FM-06 research series · v0.2.0 · 9 December 2026, 94 pages.** Four separate manuscripts: The Dirichlet Research Program (30 pp.), A Candidate Sharp Conditional Bound for Prime Generation of Multiplicative Groups (18 pp.), From Enumeration to Certification (26 pp.), and Beyond Random Generation (20 pp.). New scoped evidence includes an independent numerical formulation for all 12 W09 middle cells, an 82,020-case odd-order arithmetic audit without disagreements, and a locally frozen quadratic-obstruction follow-up on (2B,3B]. At cutoff 97 the magnitude-stratified predictor reduces absolute error by 63.85% against the same-training pooled refit. These four manuscripts retain their working-draft status and original package identity. The broader full-package transfer remains open. The separate W09 v0.2.1 correction and its complete reproducibility packet are linked in the current summary above. [Series catalog](https://github.com/nousentllc/riemann-hypothesis/blob/b37419e3ce70e3acd295d32efc5ca605bf558a74/research/uriel/experiments/fm06-dirichlet-grh/reports/research-synthesis-v0.2.0/README.md) · [Artifact hashes](https://github.com/nousentllc/riemann-hypothesis/blob/b37419e3ce70e3acd295d32efc5ca605bf558a74/research/uriel/experiments/fm06-dirichlet-grh/reports/research-synthesis-v0.2.0/ARTIFACTS.md) · [Claim boundaries](https://github.com/nousentllc/riemann-hypothesis/blob/b37419e3ce70e3acd295d32efc5ca605bf558a74/research/uriel/experiments/fm06-dirichlet-grh/reports/research-synthesis-v0.2.0/CLAIM-BOUNDARIES.md).

### Historical continuation records

The earlier 9–10 December status updates and their source links are preserved in the [pre-Wave A main index](https://github.com/nousentllc/riemann-hypothesis/blob/5ac018517bd35ee5ef167956231c1d8d62cd5ae3/README.md). Their cumulative interface counts and open-gate labels describe the individual historical checkpoints. The current ledger tracks the accepted Wave B finite composition, the separate 27-cell preparation, explicit remaining analytic premises and deferred alternatives.

The GitHub file view above opens on `main`, the formalization branch. The study index opens the papers and evidence on their recorded experiment branches without requiring you to switch branches.

## Lean formalization

Build cache for a Lean formalization the proof of the Riemann Hypothesis, and of GRH for Dirichlet L-functions. The first commit is as posted by Levent Alpöge, retrieved on 2026-11-20 at <https://alpo.ge/remark.pdf>.

It has been changed since. Pull requests have deleted files the proof doesn't use, shortened proofs, and
ported it from Lean 4.33.1, which it was written for, to newer releases. The five theorems in
`src/Main.lean` still have the names and types they were published with, and the definitions
those types use, in `src/Statements.lean`, are unchanged. Their proofs are not the published
ones. `git diff --stat 40e56bab HEAD -- src` lists everything that has changed. If you want the
untouched original, check out `40e56bab` or use
[riemann-hypothesis-original](https://github.com/homeowmorphism/riemann-hypothesis-original).

## What is claimed

`src/Main.lean` proves five theorems:

| Theorem | Statement |
|---|---|
| `riemannHypothesis` | Mathlib's `RiemannHypothesis` |
| `riemannZeta_eq_zero_re` | the same, written out |
| `LFunction_ne_zero_of_half_lt_re` | L(χ, s) ≠ 0 for Re s > 1/2, for every modulus and every Dirichlet character, except the trivial character at s = 1 |
| `LFunction_eq_zero_re` | every zero of L(χ, s) with 0 < Re s < 1 has Re s = 1/2 |
| `LFunction_eq_zero_re_of_isPrimitive` | the same, for primitive characters |

[`src/Challenge.lean`](src/Challenge.lean) states the same five with `sorry` in place of the
proofs, in a file that imports only Mathlib. Comparator checks that `Main.lean` proves exactly
those statements, that it uses no axioms other than `propext`, `Quot.sound` and
`Classical.choice`, and that Lean's kernel and nanoda both accept the proof.

## Getting a build

Compiling the project takes hours on a large machine, so there is a cache of compiled files:

```bash
lake exe cache get
lake build --no-build
```

The first command needs Python 3.11 or newer. It downloads Mathlib's cache and then ours. Ours
has to match your checkout exactly. It looks for a successful CI build of the same source
(commits that only change documentation share one) and, failing that, for the baseline build
pinned in [`scripts/cache-baselines.json`](scripts/cache-baselines.json). If nothing matches,
it says so and you are left with `lake build`. The second command confirms that there is
nothing left to compile.

Don't treat the cache as a check of the proof. It contains files built from unreviewed pull
requests on volunteers' machines, and all the download verifies is that you received what was
uploaded. If you need to trust the result, build it yourself as described below.
[CACHE.md](verification/CACHE.md) explains how the cache is made.

## Checking the proof

To check the proof yourself, without the cache, take a fresh clone on a Linux machine with
[bubblewrap](https://github.com/containers/bubblewrap) installed and run:

```bash
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 lake exe mathlib/cache get
lake comparator
```

The first command fetches Mathlib's compiled files and nothing of ours. Don't use
`lake exe cache get` here, because that also downloads our prebuilt copy of the submission. The
second reads `comparator.json`, builds `Challenge` and `Main` in a sandbox with no network, and
makes the checks described under [What is claimed](#what-is-claimed).

The build is the expensive part, and compiling the submission runs its code. If you would
rather build in a VM or a sandbox of your own, fetch Mathlib's cache as above, export the two
modules yourself and hand them to Comparator:

```bash
export LEAN_ABORT_ON_PANIC=1        # as Comparator does
export LAKE_ARTIFACT_CACHE=false    # in case cache-env.sh was sourced

# in a clone where the submission has not been compiled
lake build Challenge
lake env leanexport Challenge -- $(cat export-targets.txt) > challenge.export

# wherever you build the submission
lake build Main
lake env leanexport Main -- $(cat export-targets.txt) > solution.export

# from an empty directory, with the same Lean release and comparator.json from the first clone
lake comparator --config comparator.json \
  --challenge-from-export challenge.export --solution-from-export solution.export
```

The published source was written for Lean 4.33.1, which has neither `lake comparator` nor
`leanexport`, so checking `40e56bab` itself takes two toolchains.
[An older version of this README](https://github.com/leanprover-community/riemann-hypothesis/blob/7cce738ba719a32964ca3822d0994f4c6952c7ae/README.md#checking-it)
has those steps.

We don't have a complete run on the current source yet, by either route. On the published
source the build took hours on a large machine and about 100 GB of disk, and judging needs a
lot of memory. [NOTES.md](verification/NOTES.md) says where the source came from, how the tools
and sandboxes are set up and what a passing run does and doesn't show, but it still describes
the Lean 4.33.1 setup.

## CI

Every push and pull request gets a quick check that `Challenge.lean` compiles against Mathlib
alone. A full build is too big for GitHub's runners, so pull requests are built on machines
lent by volunteers, and successful builds go into the cache. If you have a Linux machine with
plenty of memory and disk to spare, [CI-RUNNERS.md](verification/CI-RUNNERS.md) explains how to
lend it. The scripts behind all this are in [`scripts/`](scripts/) and
[`tools/ci_native/`](tools/ci_native/README.md).

## License

The submission belongs to its author and was published without a license. It is mirrored here
so that it can be checked. Commit `40e56bab` is the unmodified copy.

