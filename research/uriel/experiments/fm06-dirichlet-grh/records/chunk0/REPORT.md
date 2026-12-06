# From Singleton Budgets to Prime-Power Certificates

*FM-06 closure report, 2 December 2026*

[Academic editions and reproducibility packages](../../reports/Legacy%20Reports/README.md#full-academic-reports-for-chunk-0)

Lean proved the original chunk 0 checker equality and its soundness
over all **6,579 blocks** in `[3,131072)`, using only `propext`,
`Classical.choice` and `Quot.sound`. Both export checkers accepted the same
complete proof. Substitution removed exactly the chunk-0 native axiom
from conditional Bach and Miller. Each now retains the three native
axioms for chunks 1–3 and the explicit Dirichlet nonvanishing premise.

## Research question and exact result

The pinned LLS chunk checker advances from an original block start $a$
to $b=\min(2^{17},a+\max(1,\lfloor a/2^{10}\rfloor))$. We prove the
original equality using shared rational budgets and checked CRT words
where a budget test leaves a generator obligation. Lean prints

```lean
FM06.Chunk0.chunk0_checked : checkChunk 1024 10 3 (2 ^ 17) = true
FM06.Chunk0.good2_below131072 (q : ℕ) : 3 ≤ q → q < 2 ^ 17 → LLS.Good2 q
```

For each $q$, `LLS.Good2 q` gives a cutoff $x \le 2(\log q)^2$ and a
disjunction. The first branch gives generation of the unit group by the
pinned small generators. The second gives $64 \le x$ and
$P\le\operatorname{cesSum}(x)$ making either the divisor budget
positive or the uniform budget positive with its side condition. Applying
the pinned soundness theorem to the Boolean equality gives this
predicate at every modulus of the full half-open interval.
[Theorems and axioms](evidence/twelfth-slice/Chunk0Closure.log) ·
[Exported proof bodies](evidence/twelfth-slice/stream-audit.json)

## Cumulative proof and workload results

The paired exports below cover successive original intervals. The latest five rows also export composed theorems. The row ending at
32,803 counts the former disjoint block once, when it joins the prefix.
The two generator columns count moduli, and the comparison starts at
1,024.

| New interval | Original blocks | Contiguous total | Pointwise cases | Shared-budget cases | Paired export |
| --- | ---: | ---: | ---: | ---: | --- |
| `[3,1024)` | 1,021 | 1,021 | — | — | [Receipts](evidence/compact-low/) |
| `[1024,2048)` | 1,024 | 2,045 | 202 | 206 | [Receipts](evidence/segment/) |
| `[2048,4098)` | 854 | 2,899 | 248 | 254 | [Receipts](evidence/next-slice/) |
| `[4098,8195)` | 778 | 3,677 | 385 | 389 | [Receipts](evidence/third-slice/) |
| `[8195,10245)` | 242 | 3,919 | 173 | 174 | [Receipts](evidence/fourth-slice/) |
| `[10245,16389)` | 501 | 4,420 | 408 | 416 | [Receipts](evidence/fifth-slice/) |
| `[16389,24580)` | 426 | 4,846 | 330 | 338 | [Receipts](evidence/sixth-slice/) |
| `[24580,32803)` | 301 | 5,147 | 241 | 244 | [Receipts](evidence/seventh-slice/) |
| `[32803,49169)` | 420 | 5,567 | 363 | 367 | [Receipts](evidence/eighth-slice/) |
| `[49169,65595)` | 298 | 5,865 | 339 | 341 | [Receipts](evidence/ninth-slice/) |
| `[65595,98385)` | 418 | 6,283 | 545 | 554 | [Receipts](evidence/tenth-slice/) |
| `[98385,126539)` | 259 | 6,542 | 325 | 332 | [Receipts](evidence/eleventh-slice/) |
| `[126539,131072)` | 37 | 6,579 | 40 | 42 | [Receipts](evidence/twelfth-slice/) |

The linked proof covers all 6,579 original blocks and counts the earlier
22-block standalone certificate once. On `[1024,131072)`, shared budgets
yield 3,657 generator cases and include the 3,599 pointwise cases.
The difference of 58 counts the extra generator obligations entailed
by the shared lower budgets. [Reproducible census](audit_checkpoint.py)

## Original schedule and shared budgets

For the initial CRT segment `[1024,2048)`, `a >>> 10 = 1` and
$b=a+1$ for every row. The generator computes the bit length of $a^{1024}$ to obtain the exact `logLo` cutoff.
The bit-length boundary inequalities and the rational cutoff are checked again
in Lean. This divides the segment into 21 adjacent families, with cutoff
values from 96 through 116. Within each family, the square-root bounds,
Cesàro sum, prime weights and slope of the rational budget depend only on the
cutoff. For an anchor $B$ equal to the last block endpoint, the verified
nonnegative slope implies that the budget at `logHi B 1024` is a lower bound
for every block in that family.

The code reuses the certified prime and rational logarithm tables from the
earlier uniform-budget work. It also reuses the existing ceiling and floor
bridges. `familysrc` generates the declaration that checks each rational
Cesàro sum in short exact segments and compares the resulting prime costs to
the pinned integer weights. `FM06.LowerRows.all_accepted` checks every
endpoint and sends each row through `FM06.C11.accepted_by`, the proof of the
original `blockOK` result. The shared scan checks a non-strict comparison
with its conservative cap. A one-unit margin transfers that comparison to the original
strict divisor inequality.

The supplied pointwise survey identifies 202 moduli that need generation
with their own exact budgets. The conservative shared budgets identify 206
moduli. The set difference consists of 1,060, 1,902, 1,986 and 2,004. Those
four are additional generation proofs induced by sharing the smaller
family budget. Lean computes the ascending exception list by evaluating
the integer divisor sum on each modulus in a short family. The
`passes_or_mem` theorem proves that every modulus outside that list passes
the divisor test.

The first attempt reused the recursive shortlist from the large-modulus
campaign and asserted its list matched the ascending enumeration. Lean
rejected that equality in the first two families. Diagnostic readback
found the expected sets in a different order, with multiple visits to some
moduli. A direct bounded scan provides the exact ordered list and makes the
coverage proof independent of the shortlist traversal. The failed
attempt's two source-check logs are preserved.

## CRT certificates

The numerical search first factors each exception modulus $q$ into coprime
prime powers. For a stage taking the already covered factor $m$ to $mn$,
the input is a list of words in the allowed small primes. The product of each
word must be coprime to $q$ and congruent to 1 modulo $m$. A checked local certificate then proves that the word residues generate
every unit modulo $n$. The bitmask route starts from residue 1. The mask soundness lemma yields the original local reachability predicate.

Lean's pre-existing CRT proof lifts the coverage from $m$ to $mn$.
Given a desired residue, the previous certificate supplies a word with the
right reduction modulo $m$. The local unit group supplies the multiplicative
correction modulo $n$, while its word remains 1 modulo $m$. The CRT
combines the congruences. Induction starts with the trivial modulus 1.
At $m=q$, `FM06.Search.check_of_cover` proves the original `checkGen`
Boolean. The new Lean bridge also uses the short prime table to prove that
the letters in every word belong to the original `gensFor`. The
bridge is valid at cutoff `x < 300` and checks membership in the exact
list after truncation to `q` candidates.

The numerical generator is a source of candidate words and endpoint data.
All membership tests, word congruences, local coverage and original checker
statements are verified by Lean. The final exports carry the proof terms and
their dependency closure.

## Reworking the certificate for the independent kernel

The initial CRT implementation used a bitmask at every local stage.
Lean's kernel accepted its six-root export. Verified con-ron stopped at
`FM06.Lower.C0.Q1038.level1038._proof_1_2` with
`fuel exhausted: whnfCore`. That proof recomputed an 85-sweep mask on
the 173-residue prime factor. Its 274,550,483-byte export has SHA-256
`0099fe7281261610c554e1031a1871b720a6509603bd1aa69f63738636422509`.
The failed verification receipt records the exact fold position and exit
code.

The revised proof keeps 575 small masks. For 93 odd prime-power stages it
checks the order of one word residue `g`. If `N` is the unit-group
order, verifying that `g^(N/p)` is different from 1 modulo the local
prime power for each prime `p` dividing `N` certifies order `N`.
The existing modular-order bridge produces `reachesAll` for that factor.
The other four stages use intermediate mask checkpoints. Lean checks a
single sweep per checkpoint, proves that the checkpoints compose, and
checks coverage of the final mask.

The numerical generator selects this proof route using the estimated
number of mask applications. The estimate controls proof construction.
Membership, order, checkpoint identities and coverage all remain
kernel-checked obligations.

## Endpoint accounting

The segment requires 1,025 units of fuel for the 1,024 singleton
transitions because `go` checks zero fuel before the terminal endpoint.
The original chunk already has surplus fuel at this boundary. Its
composition theorem after both prefixes targets the remaining statement
`go 1024 10 (2 ^ 17) 129024 2048 = true`. The remaining schedule starts
with the width-two block `[2048,2050)` and contains 4,534 blocks.
Completing the original field is necessary to eliminate its native axiom
from the final conditional Bach and Miller statements.

The rebuilt segment proves the following pinned statements.

```lean
FM06.Lower.C0.go_segment :
  go 1024 10 2048 1025 1024 = true

FM06.Lower.C0.sound (q : Nat) :
  1024 ≤ q → q < 2048 → LLS.Good2 q

FM06.Lower.C0.peel_tail (f : Nat) :
  go 1024 10 (2 ^ 17) (f + 1024) 1024 = true ↔
  go 1024 10 (2 ^ 17) f 2048 = true
```

The segment export also has roots for list acceptance, exact row count,
and linkage to the original width rule. A clean numerical regeneration
matched all 24 revised source and data files byte for byte.

| Revised export check | Terminal result | Wall time |
| --- | --- | ---: |
| Lean kernel from export | Accepted, exit 0 | 130.169 s |
| Verified con-ron, two workers | Accepted 49,344 declarations, exit 0 | 307.311 s |

The six-root stream has 277,645,629 bytes and SHA-256
`7d0132482e247bb343753648a210e0dfc46b15c9b4f093d3ddad93d351f4463b`.
An independent scan matched all six theorem bodies and found only
`propext`, `Classical.choice` and `Quot.sound` among its axiom declarations.
[Proof types and axiom readback](evidence/segment/Chunk0Segment.log) ·
[Stream audit](evidence/segment/stream-audit.json) ·
[Verified checker log](evidence/segment/conron_segment.log)

The composition check established these statements under the same axioms.

```lean
checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 129024 2048 = true
∀ q : Nat, 3 ≤ q → q < 2048 → LLS.Good2 q
```

[Composition log](evidence/composition/Chunk0Composition.log)

## Direct rebuild below 1,024

All 30 original extension modules, the assembly and the soundness
theorem rebuilt from the source supplied by Claude. The Lean readback
reports the three standard axioms for the whole `[3,1024)` claim, its
two fuel tests and the reduction of the original chunk. The original
Linux Lean checker receipt records acceptance. The independent Darwin
rebuild exports 11 audited roots from the same submitted modules.
Its stream contains 268,864,042 bytes and has SHA-256
`bfeca3401c377ec2129223e7d62b6ef14e16785331223254220d8772152c077a`.
The Linux stream was supplied as a hash and log. The Darwin digest
identifies the fresh stream and its explicit root selection.

The earlier description gave 95 as the largest cutoff in `[287,1024)`.
The exact cutoff is 96 at moduli 1,022 and 1,023. The submitted block
survey and an independent exact recomputation agree for all 737 rows.
Both endpoint rows fall within the proved table bound `x < 300`.

The direct Darwin `con-ron --verified` replay accepted 44,060
declarations with five workers, exit 0, in 15,660.983 seconds.
This verdict applies to the rebuilt stream from Claude's original proof.
The three standard axioms are its full exported axiom set. The compact proof
has its own two acceptance receipts, and the archived Linux Lean-checker
verdict applies to the earlier Linux stream. [Lean readback](evidence/stretch/Chunk0.Good2Low.log) ·
[Direct export audit](evidence/stretch/stream-audit.json) ·
[Terminal con-ron receipt](evidence/stretch/conron_low.json) ·
[Full log](evidence/stretch/conron_low.log)

## Compact proof of the same prefix

To test whether the verifier cost comes from the witness representation,
the CRT construction was also applied to the 737 original blocks
`[287,1024)`. There are 33 cutoff families. Their per-family lower budgets
give 202 generation exceptions, including the 199 reported by the
pointwise survey. The 613 local stages use 545 small masks, 64 order
certificates and four checkpointed masks. Lean combines these rows with
the existing 284-row proof to certify the same original `blockOK`,
`Good2`, fuel and tail-reduction statements through 1,024.

The compact proof has separate proof terms and its own 11-root export.
It uses the same LLS and Ankeny pins as the direct replay. The alternate
proof keeps the original schedule and exact mathematical target. Its proof
bodies, exported dependencies and worker count differ from the direct replay. The wall times document
recorded runs under those settings. A quantitative speedup estimate
requires matched conditions and repeated runs.

| Compact prefix export check | Terminal result | Wall time |
| --- | --- | ---: |
| Lean kernel from export | Accepted, exit 0 | 445.727 s |
| Verified con-ron, two workers | Accepted 49,609 declarations, exit 0 | 1,116.078 s |

The compact stream has 277,483,972 bytes and SHA-256
`dd39d0881619916798482109bbede6d2e475b20734a02af39d40f89730b7e7fc`.
Its proof bodies cover all 11 named roots, including the positive and
negative fuel controls. An independent scan found only the three
standard axioms. These are observed wall times while other replays
were running on the same machine. A clean run regenerated all 36
source and data files byte for byte. [Type check](evidence/compact-low/Chunk0AlternateLow.log) ·
[Compact stream audit](evidence/compact-low/stream-audit.json) ·
[Verified checker log](evidence/compact-low/conron_segment.log)

## The first width-two and width-three blocks

The next contiguous segment consists of 512 width-two blocks followed
by 342 width-three blocks. In the original width rule the last of those
blocks is `[4095,4098)`. The Lean proof checks exactly those endpoints.
The mathematical coverage extends across the change of width at 3,072.

The 23 shared budgets, with cutoffs from 116 through 138, leave 254
generator cases. The pointwise survey flags 248. The standard-axiom
proof certifies `go 1024 10 4098 855 2048 = true`,
`LLS.Good2 q` for `2048 ≤ q < 4098`, and exact interior composition
with the original chunk. Lean composes it with the earlier prefix to
obtain the remaining whole-chunk obligation
`go 1024 10 (2 ^ 17) 128170 4098 = true`. The range from 4,098 to
131,072 contains 3,680 original blocks.

The six-root export contains 279,075,635 bytes and has SHA-256
`fba3474a276d96532e4ff1b782877604dd47c037a70cdc88b587038a2e9a0c35`.
The default Lean kernel accepted it in 274.062 seconds. Verified
con-ron accepted 50,906 declarations with one worker, exit 0. Its
1,442.598-second wall time includes a suspension of about seven minutes
while the compact-prefix check finished. A clean run regenerated all
27 source and data files byte for byte. [Proof types and axioms](evidence/next-slice/Chunk0NextSegment.log) ·
[Verified checker log](evidence/next-slice/conron_segment.log) ·
[Contiguous composition](evidence/next-composition/Chunk0NextComposition.log)

## Contiguous coverage through 8,195

The next 778 blocks in `[4098,8195)` follow the original widths 4
through 7. The final block is `[8188,8195)`. The proof uses 25 shared
cutoff budgets, with cutoffs 138 through 162. There are 389 generator
cases under the shared budgets and 385 in the pointwise survey. Lean
checks 1,318 small mask stages, 192 modular-order stages and ten
checkpointed masks over the composite moduli in this segment.

The six-root export is 284,175,009 bytes with SHA-256
`eedc65f247770e49d6d6780603a5a0fa60f70170f89af03cdb58dce591e128f0`.
The Lean kernel from export accepted in 349.572 seconds. Verified
con-ron accepted 54,822 declarations in 445.812 seconds, exit 0. The
source and data regenerated byte for byte across 30 files.

The final contiguous composition covers 3,677 original blocks and
checks the following reduction under the three standard axioms.

```lean
checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 127392 8195 = true
∀ q : Nat, 3 ≤ q → q < 8195 → LLS.Good2 q
```

The residual schedule has 2,902 original blocks. It contains the two
disjoint certificates described below, which account for 23 of those
blocks. [Proof types and axioms](evidence/third-slice/Chunk0After4098Segment.log) ·
[Verified checker log](evidence/third-slice/conron_segment.log) ·
[Contiguous composition](evidence/third-composition/Chunk0ThirdComposition.log)

## Verification at the earlier resource limit

The same construction certified the entire original block
`[32771,32803)`. Its common cutoff is 216. The 31 passing divisor cases and
the one fallback at modulus 32,802 establish the original block despite
the Linux run's reported 7 GB failure on the whole-modulus bitmask.
Here the CRT factors are 2, 3, 7, 11 and 71. The largest local mask
therefore has 71 positions.

The independent export for this block uses only the standard three
axioms. The default Lean kernel accepted it in 66.477 seconds, and verified
`con-ron` accepted 43,843 declarations in 82.218 seconds with one
worker. The export is 268,439,213 bytes with SHA-256
`e2fa65eef31c18175e6de39d87b95ac1a6b73e4647235d56a8865be8b801dc6b`.
This was a standalone certificate at the earlier resource limit. At that
checkpoint, the contiguous proof ended at 8,195. The linked proof below
now includes this block.

## The widest cutoff family

The shared-budget census identified `[123861,126539)` as the
widest remaining family by modulus count. Its 22 block endpoints match
the original schedule and its 2,678 moduli have cutoff 275. Both the
pointwise survey and the shared budget identify 28 generator cases.
The largest local CRT factor is 601.

A single direct scan would combine thousands of divisor sums in one
kernel reduction. The revised generator proves the family with eleven
ascending lists of at most 256 moduli. The smaller interval theorems
each establish the same budget or generator alternative. A case split
on the interval endpoints transfers those conclusions to the original
blocks. The split occurs inside the proof of the per-modulus budget.
Lean checks the original 22 blocks and their original linking.

The six-root export is 271,294,862 bytes with SHA-256
`df5e7c1659d8e1d9b456109f039acec83b937640479dbd6826f31b3a7706f09f`.
The Lean kernel from export accepted in 142.421 seconds. Verified con-ron
accepted 45,041 declarations in 153.004 seconds with one worker.
Its exported axiom set is the standard three. The source and numerical
certificate regenerated byte for byte. [Proof types and axioms](evidence/dense/Chunk0DenseSegment.log) ·
[Proof export audit](evidence/dense/stream-audit.json) ·
[Verified checker log](evidence/dense/conron_segment.log)

## Schedule profile from 2,048

The independently regenerated numerical schedule from 2,048 through
131,071 matched all 4,534 original blocks and their exact cutoffs in the
supplied survey. Grouping them gives 162 shared cutoff budgets. The
pointwise survey identifies 3,397 generator cases. The conservative shared
budgets increase that figure to 3,451. The largest prime-power factor is
2,401, at modulus 72,030. Only two factors reach 2,048, and nine reach
1,024. This is a numerical workload analysis. Each family and every
claimed exception still needs a checked certificate.

Most of the remaining local searches are much smaller than the whole
modulus. For the largest cases, modular-order proofs can replace local
bitmask sweeps. This targets the cost of computing full-size marks that
caused the original reported memory failure at modulus 32,802.

Two local proof probes checked the largest factors on this profile.
The generator word `[61]` gives a full-order residue modulo $7^4=2401$
for modulus 72,030. For modulus 65,910, the two short seed words
`[31]` and `[61]` individually fail a full-order test modulo $13^3=2197$.
Their product word `[31,61]` gives residue 1,891 and passes the three
prime-divisor tests for unit-group order 2,028. Lean verified both order
claims and the resulting exact `checkGen 72030 250 = true` and
`checkGen 65910 246 = true` under the standard three axioms. These are
generator proofs for those moduli. Their enclosing blocks remain
separate proof obligations.


## Two-word witnesses for power-of-two factors

Lean proved a local reachability criterion from two allowed words. At a
local modulus divisible by four, a unit congruent to 1 modulo four
generates a subgroup staying in that residue class. When it has half
the unit group's order, an allowed unit congruent to 3 modulo four
forces the enlarged subgroup to be the full group. Finite-group closure
then gives the original executable reachability predicate. Two exact
modular power checks certify the power-of-two order.

The two largest power-of-two probes use factor 1,024. At modulus
15,360, the words `[7,11]` and `[7]` give local residues 77 and 7. At
107,520, `[13]` and `[11]` give 13 and 11. Both order witnesses have
128th power congruent to 513 and 256th power congruent to 1 modulo 1,024.
The verified proof replaces 13 or 20 checkpointed sweeps at the large
stage and proves `checkGen 15360 185 = true` and
`checkGen 107520 268 = true`. The smaller CRT stages still use masks.

Both export checkers accepted the five-root standard-axiom export.
The Lean checker took 16.849 seconds. Verified con-ron
accepted 9,580 declarations in 32.193
seconds. The 38,687,671-byte stream has SHA-256
`da2ae761c2462c1b3046d52800f178946bc09d97566ae01ac08580336f7c5393`.

The numerical survey found proposed pairs for 837 even stages at
modulus at least eight, including all 51 checkpoint stages in the
numerical profile from 2,048. The two checked generator proofs leave
their enclosing original blocks for separate assembly. [Lean readback](evidence/even-order/Chunk0EvenProbe.log) ·
[Both checker receipts](evidence/even-order/) · [Candidate census](even-order/candidate-census.json)


## Width-eight and width-nine blocks through 10,245

The next 242 original blocks cover `[8195,10245)`. The nine cutoff
families use cutoffs 162–170. Pointwise budgets leave 173 generation
cases and shared budgets leave 174. Those certificates use 589 small
masks, 108 modular-order proofs and two checkpointed masks. A clean
regeneration matched all 12 evaluated source and data files, including
the generation metadata.

Both export checkers passed. The Lean checker took 144.831
seconds and verified con-ron accepted 48,892
declarations in 228.529 seconds. The six-root stream has
276,704,390 bytes and SHA-256
`9002480a2efedaf46d7e3fe3871159bcf4731fb29cad5d7bf76c838cc8bfa870`. [Verification receipts](evidence/fourth-slice/)

Lean composed this batch under the three standard axioms, giving the
original `LLS.Good2 q` for `3 ≤ q < 10245`. The exact tail equivalence is

```lean
checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 127150 10245 = true
```

That gives 3,919 contiguous original blocks. Of the 2,660 original
blocks in the tail, the two disjoint independent checks cover 23,
leaving 2,637 open original blocks. [Composition and axioms](evidence/fourth-composition/Chunk0FourthComposition.log)


## Width-ten through width-fifteen blocks through 16,389

The 501 original blocks in `[10245,16389)` run from `[10245,10255)`
to `[16374,16389)`. Their 19 cutoff families span 170–188. The independent
pointwise survey gives 408 generation cases. The shared lower family
budgets give 416, including eight additional moduli. The generated
certificates cover 415 of these cases with 1,455 local masks, 238 order
tests and four checkpointed masks.

The remaining case, `checkGen 15360 185 = true`, imports the earlier
two-word proof. At the local factor 1,024 the word `[7,11]` has residue 77
and order 256. The word `[7]` supplies the residue outside the cyclic
subgroup, witnessed modulo four. The first proof appears in the export as
a proof-bearing dependency. This removes the need to generate 13 mask
sweeps for that factor. [Proof dependency audit](evidence/fifth-slice/reuse-audit.json)

A clean regeneration matched all 24 source and data files, including
generation metadata. Repeating the preceding slice with the default
generator also reproduced all 12 previously archived files.

Both checkers accepted the six-root export. The Lean export checker
finished in 85.616 seconds. Verified con-ron accepted 55,708
declarations in 81.280 seconds with two workers. The
286,267,883-byte stream has SHA-256 `a12566ec326b6a506b6f914ff9509dcca51525ea689221e3456188fab685693b`.
The stream audit found the selected proof bodies and exactly the three
standard axioms. [Statement and axiom readback](evidence/fifth-slice/Chunk0After10245Segment.log) ·
[Checker receipts and export audit](evidence/fifth-slice/)

The Lean composition proves `LLS.Good2 q` on `[3,16389)` and gives the
exact remaining obligation under the same axiom set.

```lean
checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 126649 16389 = true
```

The reduction consumes exactly 501 additional units of fuel.
[Composition and axioms](evidence/fifth-composition/Chunk0FifthComposition.log)

## Width-sixteen through width-twenty-three blocks through 24,580

The 426 original blocks in `[16389,24580)` run from `[16389,16405)`
to `[24557,24580)`. The 17 cutoff families range from 188 to 204.
The pointwise survey finds 330 moduli requiring generation. The shared
family budgets leave 338, including eight additional moduli. The
generation proofs use 1,259 local masks, 187 modular-order tests and two
checkpointed masks. A clean run regenerated all 21 files, including
the generation metadata.

One of the eight extra cases is `q = 18390`. Its factor 613 is the
largest local modulus in this batch. The word `[7,13]` has product 91
and preserves the earlier factor 30. The local group has 612 units.
Raising 91 to exponents 306, 204 and 36 modulo 613 gives 612, 547 and
190. These tests exclude a proper order because 2, 3 and 17 are all
the prime divisors of 612. The original `checkGen 18390 192 = true`
and its supporting order proof both appear in the verified export.
[Proof dependency audit](evidence/sixth-slice/order-audit.json)

Both export checkers accepted the six-root export. The Lean checker
took 105.942 seconds. Verified con-ron accepted 53,741
declarations in 196.302 seconds with two workers. The
282,755,604-byte stream has SHA-256 `ee67b992bfdde5eca5e55961b48edf732411a444391e0b537c08f3d3d6d288dc`.
The proof uses the three standard axioms.
[Statement and axiom readback](evidence/sixth-slice/Chunk0After16389Segment.log) ·
[Checker receipts and stream audit](evidence/sixth-slice/)

Lean composed the segment with the preceding prefix. The new result
gives `LLS.Good2 q` on `[3,24580)` and the exact tail equivalence under
the same axioms.

```lean
checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 126223 24580 = true
```

[Composition and axioms](evidence/sixth-composition/Chunk0SixthComposition.log)

## Linking the 300-block tranche to the verified block at 32,771

The 300 original blocks in `[24580,32771)` begin with `[24580,24604)`
and end with `[32740,32771)`. The 13 cutoff families run from 204
through 216. Pointwise budgets give 240 generator cases. Shared family
budgets leave 243, including three additional moduli. The new proofs use
951 local masks, 130 modular-order tests and five checkpointed masks.

The earlier standalone certificate for `[32771,32803)` includes the
generator proof at 32,802. The linked run regenerates its identical
budgets and word-witness data and gives the source declarations distinct
module and namespace names. This lets them coexist with the earlier
singleton segment. The input comparison found only namespace and import
renaming in the source and byte-identical numerical inputs.
[Frontier equivalence record](frontier-32803-link/equivalence.json)

Lean proves that the appended 301-block schedule follows the original
width rule. The new export contains both supporting segment proofs and
the established frontier reduction. Both checkers accepted its six
selected roots under the three standard axioms. The Lean export checker
took 78.261 seconds. Verified con-ron accepted
51,439 declarations in 73.958 seconds with two
workers. The 279,507,583-byte stream has SHA-256
`2b78452e92317e533ec486a02bcb29c201c8f42f6451ce36bcea1ca1b3fb955d`. Clean regeneration matched all 18 new files and
all six renamed frontier files, including generation metadata.
[Checker receipts and export audit](evidence/seventh-slice/) ·
[Supporting proof identifiers](evidence/seventh-slice/link-audit.json)

The composition gives `LLS.Good2 q` on `[3,32803)` and uses exactly
301 more units of fuel in the original recurrence.

```lean
checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 125922 32803 = true
```

[Composition and axioms](evidence/seventh-composition/Chunk0SeventhComposition.log)

## The 420-block segment and the composed export through 49,169

The original widths range from 32 to 47. The first block is
`[32803,32835)` and the last is `[49122,49169)`. There are 18 cutoff
families, with cutoffs 216 through 233. There are 363 pointwise generation
cases. Shared lower budgets add 33,670, 35,040, 38,160 and 45,696, giving
367 cases. The local witnesses comprise 1,531 masks, 188 modular-order
tests and seven checkpointed masks. Regeneration reproduced all 21
generated source and input files, including generation metadata.

The two largest local factors are `11^3 = 1331` at 39,930 and
`37^2 = 1369` at 41,070. Both CRT steps use the one-letter prime word
`[61]`, which is 1 modulo the accumulated factor 30. At 1,331,
the unit order is 1,210 and the three proper-order control residues
for its prime divisors 2, 5 and 11 are 1,330, 124 and 727. At 1,369,
the unit order is 1,332 and the controls for 2, 3 and 37 are 1,368,
787 and 149. Lean checks the local reachability proofs and their
use in the corresponding generator cases.
[Exact schedules and witnesses](eighth-slice/)

The export selects six roots for the new interval and two more for
the composed prefix. The export uses the previously verified compact
proof through 1,024 and the same interval proofs above it. Lean also
built the direct link to the preceding prefix with the same types
and axiom closures. The direct export was superseded by the compact
export after its Lean checker was deliberately stopped. The exported
composition theorems establish `LLS.Good2 q` throughout
`[3,49169)` and the following equivalence for the original checker.

```lean
checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 125502 49169 = true
```

Both checkers accepted the same 360,573,364-byte stream.
Lean replay took 454.811 seconds. Verified con-ron accepted
117,127 declarations in 1,004.233 seconds with
two workers. The stream SHA-256 is
`3663d7dcc4fe2e6b181ef5ebf7f572044b52b9d11221ca147b3f1c4fa1715b17`. The serialized axiom inventory is the standard three.
The link audit identifies the compact prefix theorems through 1,024,
their composition through 32,803, and both large-factor order proofs
in the same stream.
[Proof types, axiom inventory, and checker receipts](evidence/eighth-slice/) ·
[Direct composition preflight](evidence/eighth-direct-preflight/)

The first compact export loaded an earlier all-mask module for the
original singleton block containing 1,038. Lean accepted the stream,
and verified con-ron exhausted reduction fuel at
`FM06.Lower.C0.Q1038.level1038._proof_1_2`. The module search path
gave historical support precedence over the published CRT build.
The replay was rebuilt with the published order certificate first.
The final stream contains `FM06.OrderWitness.reaches_Q1038_N173`.
[Failed replay and import-precedence evidence](evidence/eighth-shadowed-module/)

## Crossing 65,536 on the original schedule

The 298 blocks begin with `[49169,49217)` and end with
`[65532,65595)`. The terminal block crosses 65,536 and still has
width 63 because the original step uses the left endpoint. Width 64
first applies at the next scheduled start, 65,595. The 13 consecutive
cutoffs range from 233 to 245. Shared lower budgets give 341 generator
cases. The two moduli absent from the 339-case pointwise set are
53,508 and 55,200. Certifying these cases used 1,458 local masks,
196 modular-order tests and five checkpointed masks. All 18 generated
source and input files reproduced byte for byte.
[Exact schedules and witnesses](ninth-slice/)

The largest factor is `11^3 = 1331` at modulus 55,902. The prime
word `[5,17]` multiplies to 85, which is 1 modulo the preceding
CRT factor 42. The unit group modulo 1,331 has size 1,210.
The residues for the proper-order exponents at prime divisors
2, 5 and 11 are 1,330, 735 and 1,211. The full-order check
therefore verifies `reachesAll 1331 [85] = true`. For 53,760,
the factor 512 uses a different certificate. The local word residues
11 and 13 reach all 256 units. The checker validates ten successive
mask transitions and the final cover. The serialized order and
checkpoint proofs both appear in the composed export.

The linked recurrence consumes 298 units of fuel. The new prefix
theorems combine the earlier proof through 49,169 with the coverage
proof of the new interval.

```lean
checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 125204 65595 = true
```

Both checkers accepted the same 372,982,283-byte stream with SHA-256
`3eb8e2d78679ca0c45164aac8737f36b7c34aea528be43b9d566aacd682f5f25`. Lean replay took 498.259 seconds.
Verified con-ron accepted 127,693 declarations in
811.463 seconds with two workers. The stream audit records
the eight root proof bodies and the three serialized axioms. The link
audit also identifies both previous prefix theorems and the published
order certificate for modulus 1,038.
[Checker receipts and export audits](evidence/ninth-slice/)

## Bringing the largest local factors into the original schedule

The 418 new original blocks begin with `[65595,65659)` and end with
`[98290,98385)`. Their widths range from 64 to 95 and their 19
consecutive cutoffs range from 246 to 264. Sharing lower budgets by
cutoff adds nine generator cases to the 545 pointwise cases. The
resulting 554 generator proofs use 2,387 masks, 357 order certificates
and seven checkpointed masks. All 24 generated source and data files
reproduced byte for byte.
[Exact schedules and witnesses](tenth-slice/)

The earlier local probes at 65,910 and 72,030 established the generator
equalities for the factors 2,197 and 2,401. The current proofs establish
the full enclosing blocks `[65851,65915)` and `[71990,72060)`.
For 2,197 the word `[31,61]` has product 1,891. For 2,401 the
word `[61]` has product 61. Both products are 1 modulo the accumulated
factor 30. The certificates verify the full unit-group order through
the modular powers against each prime divisor of the order.

A third factor illustrates the difference between certificate selection
and proof replay. At 79,860 the factor 1,331 uses `[61]` after covering
60. The generator records 605 sweeps for the candidate mask search. Lean
verifies the modular-order certificate for that stage. The sweep
count describes the generator's selection work. The export audit
locates all three order proofs in the composed stream.

The new linkage consumes 418 units of fuel from the already verified
prefix through 65,595. The exact tail equivalence is

```lean
checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 124786 98385 = true
```

Both checkers accepted the same 394,365,000-byte stream with SHA-256
`a8fa10cf2f504baf4074d22bf965b43dc4cda83d8441494961aeaefe9b808640`. Lean replay took 726.159 seconds.
Verified con-ron accepted 145,361 declarations in
1,045.674 seconds with two workers. The proof audit records
the eight selected proof bodies, six interval roots and two composed
prefix roots, plus the three serialized axioms. Both previous prefix
theorems and the published order certificate at 1,038 are present.
[Checker receipts and export audits](evidence/tenth-slice/)

## Interpreting the verifier receipts

The Lean and verified con-ron verdicts for the preceding prefix are for the same
408,449,299-byte stream. Both share its exact formal statement and
serialization. The stream audit requires proof-bearing roots under the
three standard axioms. The logged all-mask and shadowed-module failures at
1,038 localize specific reduction limits. The archive retains both
failed runs and the subsequent order-certificate and import-order
corrections. The direct Darwin and compact stream receipts retain their
own roots, hashes and worker settings. [All-mask failure](evidence/development/all-mask/) ·
[Import precedence correction](evidence/eighth-shadowed-module/) ·
[Terminal proof export](evidence/eleventh-slice/)

## Linking the formerly disjoint proof through 126,539

The new interval `[98385,123861)` contains 237 original blocks of widths
96 through 120, with cutoffs 264 through 274. The shared budgets leave
304 generator cases, including all 297 pointwise cases. Generation
emitted 1,325 local masks, 196 odd-order certificates and one checkpoint
certificate. It imported an already checked generator proof at 107,520.
The other 303 generator cases were checked from their generated data.

Modulus 107,520 lies in the original block `[107477,107581)`, with
cutoff 268. The imported proof establishes
`checkGen 107520 268 = true`. Modulo 1,024, the residue 13 has order
256, and 11 lies outside its subgroup since it is 3 modulo four.
The default generated candidate for that case used a 20-transition
mask checkpoint. Selecting the imported order proof changed one
generated lift module, its witness data and generation metadata.
Both routes generate identical original schedules and budgets.
The default build stopped before export. The comparison describes
the generated proof structures. [Proof selection and source hashes](eleventh-slice/proof-selection.json)

The prefix first reaches 123,861 after consuming 237 units of fuel.
The published dense segment then supplies the 22 transitions through
126,539 using its original proof sources. Its previous standalone
receipt remains a record of those same blocks. The linked prefix consumes
259 additional transitions and leaves the exact call

```lean
checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 124527 126539 = true
```

Both checkers accepted the same 408,449,299-byte stream with SHA-256
`7b683e9bfd8baa91feb27503533ed28f46e11719699c57197c5a8be336960ac3`. Lean replay took 857.824 seconds.
Verified con-ron accepted 156,479 declarations in
984.523 seconds with two workers. The export has six
roots for the new interval and two for the linked prefix. The link audit
locates the intermediate prefix, both earlier dense proofs of coverage
and tail reduction, and the imported proof at 107,520.
[Checker receipts and export audits](evidence/eleventh-slice/)

## The final 37 blocks and terminal guard

The 4,533 moduli in `[126539,131072)` span two cutoff families. Cutoff
276 covers the first 21 blocks through 129,148 and leaves 26 shared
generator cases. Cutoff 277 covers the other 16 and leaves 16. The
40 pointwise cases are a subset of the 42 shared cases. Sharing adds
moduli 127,470 and 130,416.
The generated witnesses have 212 local stages, of which 189 use masks
and 23 use modular-order certificates. The largest local prime-power
factor is 613 at modulus 128,730. The final clipped original block is
`[131045,131072)`. Clean regeneration matched all six input files.
[Generation and budget data](twelfth-slice/) · [Lean proofs](twelfth-slice/Chunk0After126539Segment.lean)

Before the final tranche the original recurrence carries 124527 units
of fuel. The peeling theorem consumes one per original transition.
After 37 steps it leaves `go 1024 10 (2 ^ 17) 124490 (2 ^ 17) = true`.
Lean reduces the terminal clause with positive fuel by reflexivity.
The resulting full checker equality has exactly the upstream
`LLS.chunk2_ok_0` type.

An independent residue-queue control reached all units for each of
the 212 local stages. At the largest factor 613, removing the single
word 211 leaves only the identity, compared with 612 reachable units
with the witness. [Control and receipt](evidence/twelfth-slice/literal-unit-control.json)

The full export has **410,231,615 bytes** and SHA-256 `66df92aca2ad61b0a5650357a8341fc720f4834f20ea84619a463d5af58f2dd4`.
It contains the six last-interval roots, the full equality and its
soundness. The link audit confirms ten named supporting proofs, including
earlier peeling theorems, the submitted singleton acceptance theorem and
the reused order-based proofs. The default kernel accepted in
1047.554 seconds. Verified con-ron accepted **157,895
declarations** in 1184.384 seconds with two workers.
Two initial cached builds stopped at missing prior import directories.
Restoring the directories resolved both errors before export. A
subsequent export loaded a same-named older module for the direct
low-range proof. We stopped three rechecks of those exports when
the source mismatch was identified. The selected replay gives
precedence to the published compact composition, and its export
contains that proof body and its compact tail equivalence. Both
runs use the same generated final-tranche inputs. The archived
selection record preserves the initial stream and log hashes. [Replay verdicts and audit](evidence/twelfth-slice/) ·
[Reproduction commands](REPRODUCTION.md#close-the-original-chunk-0-equality)

## The conditional Bach and Miller axiom change

Lean checked `FM06.Chunk0.Consumers.finite` on the original domain
`3 ≤ q < 2^2500` and gave the following downstream types.

```lean
FM06.Chunk0.Consumers.bach
  (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) : Ankeny.BachSubgroupBound 2
FM06.Chunk0.Consumers.miller
  (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) : Miller.MillerStatement 2
```

The finite partition follows the pinned LLS `Finite2.lean` (GPL-3.0)
via the prior local join. A source comparison confirms that the first
branch alone changed and that the Bach and Miller declarations have
identical text. [Source comparison](evidence/conditional-closure/source-delta.json)
The same-session comparison with the preceding constructions records
one removal from each closure, `LLS.chunk2_ok_0._native.native_decide.ax_1_1`,
and no new axioms. Chunks 1–3 remain the native finite inputs.
Twelve of the fifteen original fields have standard-axiom proofs.
The exact build and replay of the pinned premise-discharge chain
remains a separate open obligation.

The two-root conditional export has 892,679,808 bytes and SHA-256
`1a6b7fd743a4f13c77f76faf5dfcf36e30564296dbd77e18d91500ac9882f25a`. The default kernel accepted relative to its six
declared axioms in 3064.113 seconds. Verified con-ron declined at the
first remaining native axiom for chunk 1, exit 2 after 33.062
seconds. This verdict identifies the remaining trust boundary for the
conditional export. The standard-axiom chunk 0 export passed both
checkers. [Consumer statements and receipts](evidence/conditional-closure/) ·
[Exact axiom change](evidence/conditional-closure/axiom-delta.json)
