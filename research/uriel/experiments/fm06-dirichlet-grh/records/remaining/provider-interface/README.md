# The provider interface and the cost of loading its main theorem

## Research question

The new finite certificates remove all fifteen native computation axioms from the
conditional Bach and Miller construction. To turn either result into a theorem
without a GRH premise, the wrapper must supply a proof of a particular proposition.
We tested whether the provider and the consumer state the same proposition,
measured which modules the original wrapper requires, and investigated which
ancillary class-number results can be reproduced independently. The findings
remain tied to the LLS and provider revisions. [Original wrapper](https://github.com/senamakel/lls-grh/blob/649ccd812871bba1c41e7a9783ac267d4bdce574/Unconditional/LLSUnconditional.lean) · [Provider main module](https://github.com/leanprover-community/riemann-hypothesis/blob/507a75d91d131d627b380df4e32f6e9fb21dd067/src/Main.lean)

## The proposition under test

For every nonzero natural modulus, every complex Dirichlet character of that
modulus, and every complex argument with real part greater than one half, the
Dirichlet L-function is required to be nonzero. The clause `χ ≠ 1 ∨ s ≠ 1`
excludes the principal character at the pole. We rebuilt both original statement
sources, proved that the two named propositions are equal by reflexivity,
and transported an arbitrary inhabitant by the identity function. The proof
of equality needs no supplied GRH witness. The transported conclusion still
requires its argument. In a negative control, replacing the strict threshold
of one half by one caused Lean to reject the reflexivity term. That failure
tests definitional equality alone. [Positive declarations](ProviderPremise.lean) · [Changed threshold](ChangedThreshold.lean)

## Provider source closure

We verified all 149,396 source blobs against the pinned
Git tree and applied the installed Lean compiler's Lake header parser to their
complete text. The closure includes each requested root. Counts of directed
edges deduplicate repeated imports within a single file. The following counts
refer only to project modules. External direct imports are counted separately.

| Root | Project modules | Internal import edges | Source bytes | Distinct external direct imports |
|---|---:|---:|---:|---:|
| Provider Main | 149,395 | 725,379 | 872,021,066 | 355 |
| Class-number module | 6 | 5 | 94,900 | 2 |
| Union | 149,395 | 725,379 | 872,021,066 | 355 |

The six-module intersection is the entire class-number branch. Removing the
explicit class-number import from the wrapper would save zero provider modules
as long as it still imports Main. The sole project source outside the union is
the challenge specification. A module dependency can carry declarations that
the final proof term never references. Consequently these counts determine
which modules must be available for a stock source import and leave the
size of a theorem-specific proof export to measurement. [Import graph summary](provider-import-closure.json)

## Cache identity and direct artifact verification

The input fingerprint is `24217f81cdf89761158c02f1e6993b21471b342f732b0aa602e47b770116e621`. The published cache
build is at `2e43e1406f4398c615e1e527eeb3334600726cc4`. Its source tree, Lake configuration,
locked dependency manifest and Lean release agree with the wrapper's provider pin.
We compared every row of the public artifact map with the immutable module
manifest. There were 149,395 matched modules.
The compressed manifest occupied 10,984,674 bytes and the map
6,722,788 bytes. Each of the two directly requested public
module archives matched the SHA-256 in that manifest. Main was 3,561 bytes
and the class-number root was 99,023 bytes compressed. Each is a single
module artifact. Its byte count excludes imported modules.
[Inventory, keys and hashes](provider-input-inventory.json) · [Provider release descriptor](https://github.com/leanprover-community/riemann-hypothesis/blob/507a75d91d131d627b380df4e32f6e9fb21dd067/scripts/cache-baselines.json)

## Formal measurements

Each row reports successful terminal verdicts from the Lean export checker and
verified con-ron on the same byte stream. Axiom inventories list `propext`,
`Classical.choice` and `Quot.sound`. Each wall time belongs to its recorded
local run. Other experiments overlapped during the campaign.

| Proof export | Bytes | Lean seconds | Verified con-ron seconds | Accepted declarations | SHA-256 |
|---|---:|---:|---:|---:|---|
| [Identity and transport of the GRH premise](evidence/premise/result.json) | 355,693,244 | 157.694 | 131.648 | 51,927 | `2ae2bd11987541d938b06b0e8b61166207c58e0555c2645d126f9e50c7c00f7d` |
| [Two provider class-number theorems](evidence/class-import/result.json) | 541,432,409 | 226.119 | 152.499 | 69,264 | `91abc995250bc096ab0efc375ea63ed8634ff762699f6f37c993a016f1fce5fd` |
| [Original isolated class-number declaration](evidence/class-bridge/result.json) | 543,209,414 | 281.600 | 136.306 | 69,397 | `3d028b5e743021bee32ec6ee6fe7c308006236303e9db98544335c0d29f5f278` |

For the class-number import, stock Lake compiled the six provider modules from
pinned source with the original package settings and nine matching locked
dependencies. The displayed job total includes cached dependencies. Its two
theorem roots are `GlobalTheory.exists_isIdealClassPoint` and
`GlobalTheory.LFunction_one_and_mean_log_eta`. The ancillary bridge is the
declaration named `classNumberFormula` inside the original wrapper. Its
isolated test uses only the class-number import and `LLS.Statement2` and
preserves the original declaration bytes. The unmodified encompassing file
has the additional dependency on Main.

Stock Lake built `+LLS:olean` in 12739.796 wall seconds (1715.457 child CPU seconds). The subsequent no-build check exited zero. All 151 regular files in the original LLS archive matched the checkout before and after the build. [LLS build receipt](evidence/lls/umbrella-result.json) Before the final umbrella build, a 4-worker Lake invocation completed the original sixteen constant-11/4 targets in 7865.513 wall seconds (15014.416 child CPU seconds). It reused four completed modules and built twelve. Their original native proofs belong to a different constant from W03. [Prerequisite receipt](evidence/lls/native-prerequisites.json) The first serial umbrella attempt was stopped at a completed module boundary after 2230.299 seconds. Its completed objects were retained. [Initial attempt](evidence/lls/serial-attempt/umbrella.json)

## Loading the unmodified wrapper with bounded inputs

Each row invokes the upstream wrapper byte for byte, with the compiled provider statement and the independently rebuilt class-number module available. The rows vary the provider objects restored from its hash-checked cache. The diagnostic names the first unavailable import in that environment. A compiler can encounter an import before it inspects any theorem body.

| Provider objects supplied | First missing module or prefix | Lean exit | Evidence |
|---|---|---:|---|
| Main root | `Development.AutomorphicArithmetic.CharacterBoxes.ClaimStrip` | 1 | [Receipt](evidence/wrapper/preflight/probe-result.json) |
| Add HalfPlane and ClaimStrip | `Development.AutomorphicArithmetic.CharacterBoxes.MainConclusion` | 1 | [Receipt](evidence/wrapper/strip/probe-result.json) |
| Also add MainConclusion | `Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.EveryCharacterOfLiteratureOfVWin` | 1 | [Receipt](evidence/wrapper/conclusion/probe-result.json) |
| Repeat after completing the LLS umbrella | `Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.EveryCharacterOfLiteratureOfVWin` | 1 | [Receipt](evidence/wrapper/postbuild/probe-result.json) |

The stored proof of `LFunction_ne_zero_of_half_lt_re` references one constant, `UpperTheory.FinalTheorems.everyCharacter`. It is declared in `Development.AutomorphicArithmetic.CharacterBoxes.MainConclusion`. That module's source import closure contains 149,390 provider modules, only 5 fewer than the 149,395 in Main. A direct source import of the theorem's immediate dependency would therefore save little. In the third wrapper test, the first missing module alone reaches 127,550 project modules. This count measures modules loaded by a source import. A proof-term traversal follows declaration references and can have a different size. The inspection record distinguishes type references from proof references and records the public, server and private object hashes. [Stored proof edges](evidence/wrapper/proof-edges.json)


## Boundary and reproducibility

The original provider theorem `LFunction_ne_zero_of_half_lt_re` still requires a
complete independent replay at the pinned revision. Published reports of the
large legacy build describe a different toolchain. This investigation measured
the current source and cache inventories. It did not measure the disk or RAM
requirement of a completed new full-provider replay. The next decisive W02
evidence is the exact provider theorem body, the unmodified wrapper's final
types and axioms, and terminal export verdicts on those exact roots. The
W03 conditional stream is identified separately in the main report.
[Reproduction commands](REPRODUCE.md) · [Record audit](audit_provider.py) · [W03 report](../REPORT.md)
