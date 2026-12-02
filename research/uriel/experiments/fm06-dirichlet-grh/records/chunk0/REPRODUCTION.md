# Chunk 0 reproduction

The upstream state is LLS `649ccd812871bba1c41e7a9783ac267d4bdce574`,
Lean 4.36.0 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, and the
[recorded dependency pins](../baseline/evidence/dependency-license-manifest.json).
Use a built LLS checkout with the pinned packages, Lean command-line tools,
`leanexport`, `leanchecker` and verified `con-ron`. Python 3.11 or later
provides the hashing helper used by the replay scripts.

For the archived checkpoint, `python3 -B audit_checkpoint.py` recomputes
the original-block census and reconciles 14 paired export receipts with
their proof-root inventories, log digests and export matrix. It also audits the
separate conditional export and its native-axiom refusal. This audit
uses archived data. The commands below rebuild and check the actual
proof streams.

Run from this record directory with an absolute directory for the existing
Lean binaries (`lean_bin`) and an absolute path to the built pinned LLS
checkout (`lls_checkout`). The scratch directory holds the exports, which
can occupy several hundred megabytes each.

```bash
record="$(pwd)"
records="$(cd .. && pwd)"
scratch="$(mktemp -d)"

python3 -B "$record/generate_chunk0.py" "$records" "$scratch/segment" \
  > "$scratch/generation.json"

python3 "$record/replay_stretch.py" "$scratch/low" "$scratch" \
  "$scratch/low-receipts" --bin "$lean_bin" --lls "$lls_checkout" \
  --prefix-source "$record/claude/Chunk0" --records "$records" --conron-jobs 5

python3 "$record/replay_segment.py" "$scratch" "$scratch/low" "$scratch/segment" \
  "$scratch/segment-receipts" --bin "$lean_bin" --lls "$lls_checkout" \
  --prepare-support "$records"

python3 "$record/replay_segment.py" "$scratch" "$scratch/low" "$scratch/segment" \
  "$scratch/compose-receipts" --bin "$lean_bin" --lls "$lls_checkout" \
  --composition-only

python3 "$record/audit_stream.py" "$scratch/low/chunk0_low_replay.ndjson" \
  "$scratch/low-receipts/export_low.json"
python3 "$record/audit_stream.py" "$scratch/segment/chunk0_segment.ndjson" \
  "$scratch/segment-receipts/export_segment.json"
```

The segment and low replay use separate module directories. To repeat the
standalone frontier investigation, regenerate with
`--lo 32771 --hi 32803 --mask-only`
into another empty directory, run the segment replay with that directory
as its build argument, and keep its own receipts.

The development receipts record the initial all-mask export for
`[1024,2048)`. Regenerate that candidate with `--mask-only` and the
default interval to reproduce the independent checker's reduction limit.

The compact replay through 1,024 uses the same pinned installation and
the support built by the earlier segment command.

```bash
python3 -B "$record/generate_chunk0.py" "$records" "$scratch/compact-low" \
  --lo 287 --hi 1024 --module-prefix Chunk0Mid
python3 "$record/replay_segment.py" "$scratch" "$scratch/low" "$scratch/compact-low" \
  "$scratch/compact-low-receipts" --bin "$lean_bin" --lls "$lls_checkout" \
  --support "$scratch/segment" --module-prefix Chunk0Mid --join-prefix
```

The next verified slice and its composition use the following commands.

```bash
python3 -B "$record/generate_chunk0.py" "$records" "$scratch/next-slice" \
  --lo 2048 --hi 4098 --module-prefix Chunk0Next
python3 "$record/replay_segment.py" "$scratch" "$scratch/low" "$scratch/next-slice" \
  "$scratch/next-slice-receipts" --bin "$lean_bin" --lls "$lls_checkout" \
  --support "$scratch/segment" --module-prefix Chunk0Next --conron-jobs 1
python3 "$record/replay_segment.py" "$scratch" "$scratch/low" "$scratch/next-slice" \
  "$scratch/next-composition-receipts" --bin "$lean_bin" --lls "$lls_checkout" \
  --support "$scratch/segment" --composition-only \
  --composition-file "$record/Chunk0NextComposition.lean"
```

The next slice preserves the original schedule boundary at 8,195.

```bash
python3 -B "$record/generate_chunk0.py" "$records" "$scratch/third-slice" \
  --lo 4098 --hi 8195 --module-prefix Chunk0After4098
python3 "$record/replay_segment.py" "$scratch" "$scratch/low" "$scratch/third-slice" \
  "$scratch/third-slice-receipts" --bin "$lean_bin" --lls "$lls_checkout" \
  --support "$scratch/segment" --module-prefix Chunk0After4098 --conron-jobs 1
python3 "$record/replay_segment.py" "$scratch" "$scratch/low" "$scratch/third-slice" \
  "$scratch/third-composition-receipts" --bin "$lean_bin" --lls "$lls_checkout" \
  --support "$scratch/next-slice" --support "$scratch/segment" --composition-only \
  --composition-file "$record/Chunk0ThirdComposition.lean"
```

The widest-family test uses the same support and its own scratch
directory. Its generator bounds each inner divisor scan at 256 moduli.

```bash
python3 -B "$record/generate_chunk0.py" "$records" "$scratch/dense" \
  --lo 123861 --hi 126539 --module-prefix Chunk0Dense
python3 "$record/replay_segment.py" "$scratch" "$scratch/low" "$scratch/dense" \
  "$scratch/dense-receipts" --bin "$lean_bin" --lls "$lls_checkout" \
  --support "$scratch/segment" --module-prefix Chunk0Dense --conron-jobs 1
```

Recompute the numerical schedule and prime-power profile for the remaining
tail with the following command.

```bash
python3 -B "$record/generate_chunk0.py" "$records" "$scratch/survey" \
  --lo 2048 --hi 131072 --survey-only --baseline-csv-dir "$record/claude/survey"
```

The proof manifests preserve the actual exported root names, tool versions,
command times, exit codes and stream hashes. The whole-chunk checker
continues to use the original `[3,2^17)` range and relative widths.


## Recheck the alternative for the two power-of-two stages

Use the already built prefix and segment support. The replay checks the
generic criterion, both exact local generation facts, and both pinned
whole-modulus `checkGen` facts.

```bash
PYTHONPATH="$record" python3 -B "$record/even-order/replay_even_order.py" \
  "$scratch/even-order" "$scratch/even-order-receipts" \
  --bin "$lean_bin" --lls "$lls_checkout" \
  --support "$scratch/low" --support "$scratch/segment"

python3 -B "$record/generate_chunk0.py" "$records" "$scratch/tail-candidates" \
  --lo 2048 --hi 131072 --module-prefix Chunk0After2048
python3 -B "$record/even-order/even_order_census.py" "$scratch/tail-candidates" \
  > "$scratch/even-candidates.json"
cmp "$scratch/even-candidates.json" "$record/even-order/candidate-census.json"
```


## Check the 242 original blocks after 8,195

```bash
python3 -B "$record/generate_chunk0.py" "$records" "$scratch/fourth-slice" \
  --lo 8195 --hi 10245 --module-prefix Chunk0After8195
python3 "$record/replay_segment.py" "$scratch" "$scratch/low" "$scratch/fourth-slice" \
  "$scratch/fourth-receipts" --bin "$lean_bin" --lls "$lls_checkout" \
  --support "$scratch/segment" --module-prefix Chunk0After8195 --jobs 1 --conron-jobs 1
python3 "$record/replay_segment.py" "$scratch" "$scratch/low" "$scratch/fourth-slice" \
  "$scratch/fourth-composition-receipts" --bin "$lean_bin" --lls "$lls_checkout" \
  --support "$scratch/third-slice" --support "$scratch/next-slice" \
  --support "$scratch/segment" --composition-only \
  --composition-file "$record/Chunk0FourthComposition.lean"
```

## Recheck the first export separately

After the prefix modules have been built in the replay above, use the exact
seven roots in the archived export command. The Lean path must contain the
built prefix and the pinned LLS package paths.

```bash
pinned_path="$(cd "$lls_checkout" && "$lean_bin/lake" env printenv LEAN_PATH)"
(
  cd "$scratch/low"
  export LEAN_PATH="$(pwd):$pinned_path"
  "$lean_bin/leanexport" Chunk0.Good2 -- \
    FM06.Chunk0.prefix_good2 FM06.Chunk0.go_prefix FM06.Chunk0.go_prefix_neg \
    FM06.Chunk0.checkChunk_clipped_false FM06.Chunk0.chunk0_iff_tail \
    FM06.Chunk0.chunk0_good2_of_tail FM06.Chunk0.prefix_accepted \
    > chunk0_prefix.ndjson
  "$lean_bin/leanchecker" --from-export chunk0_prefix.ndjson
  "$lean_bin/con-ron" --verified --jobs=1 --progress=5000 chunk0_prefix.ndjson
)
```

The prefix digest and both observed checker receipts are under
[evidence/prefix](evidence/prefix). The compact through-1,024 export and
the direct Darwin stream have distinct root selections and digests.
Use the exact checker hashes in the respective environment receipts
and retain the exit and timing records from any new run.


## Check all 501 original blocks in [10245,16389)

Build the earlier power-of-two replay once using `replay_even_order.py`
above. The new segment imports `Chunk0EvenProbe` for the exact
`checkGen 15360 185 = true` fallback. Use the generated fifth-slice
modules and the same prior standard-axiom support for export and
composition.

```bash
python3 -B "$record/generate_chunk0.py" "$records" "$scratch/fifth-slice" \
  --lo 10245 --hi 16389 --module-prefix Chunk0After10245 --reuse-even-probes \
  > "$scratch/fifth-generation.json"

python3 "$record/replay_segment.py" "$scratch" "$scratch/low" "$scratch/fifth-slice" \
  "$scratch/fifth-receipts" --bin "$lean_bin" --lls "$lls_checkout" \
  --support "$scratch/segment" --support "$scratch/even-order" \
  --module-prefix Chunk0After10245 --jobs 2 --conron-jobs 2

python3 "$record/replay_segment.py" "$scratch" "$scratch/low" "$scratch/fifth-slice" \
  "$scratch/fifth-composition-receipts" --bin "$lean_bin" --lls "$lls_checkout" \
  --support "$scratch/fourth-slice" --support "$scratch/third-slice" \
  --support "$scratch/next-slice" --support "$scratch/segment" --support "$scratch/even-order" \
  --composition-only --composition-file "$record/Chunk0FifthComposition.lean"

python3 -B "$record/generate_chunk0.py" "$records" "$scratch/fifth-survey" \
  --lo 10245 --hi 16389 --survey-only --baseline-csv-dir "$record/claude/survey"
```

The replay scans the six selected proof bodies and standard-axiom set
before running both export checkers. The dependency audit also locates
the proof body of `FM06.Chunk0.EvenProbe.Q15360.fallback` in the same
stream. The regeneration manifest gives a second run from fresh
outputs and the preceding schedule's unchanged default-route files.


## Check all 426 original blocks in [16389,24580)

The segment uses the default certificate generator. First build the earlier
segments and the power-of-two module as described above. The composition
imports the preceding 501-block proof, which uses that module.

```bash
python3 -B "$record/generate_chunk0.py" "$records" "$scratch/sixth-slice" \
  --lo 16389 --hi 24580 --module-prefix Chunk0After16389 \
  > "$scratch/sixth-generation.json"

python3 "$record/replay_segment.py" "$scratch" "$scratch/low" "$scratch/sixth-slice" \
  "$scratch/sixth-receipts" --bin "$lean_bin" --lls "$lls_checkout" \
  --support "$scratch/segment" --module-prefix Chunk0After16389 --jobs 2 --conron-jobs 2

python3 "$record/replay_segment.py" "$scratch" "$scratch/low" "$scratch/sixth-slice" \
  "$scratch/sixth-composition-receipts" --bin "$lean_bin" --lls "$lls_checkout" \
  --support "$scratch/fifth-slice" --support "$scratch/fourth-slice" \
  --support "$scratch/third-slice" --support "$scratch/next-slice" \
  --support "$scratch/segment" --support "$scratch/even-order" \
  --composition-only --composition-file "$record/Chunk0SixthComposition.lean"

python3 -B "$record/generate_chunk0.py" "$records" "$scratch/sixth-survey" \
  --lo 16389 --hi 24580 --survey-only --baseline-csv-dir "$record/claude/survey"
```

The reproduction manifests retain the 21 regenerated file hashes, the
six exported roots, both checker receipts, and the proof identifiers for
the order certificate and fallback at `q = 18390` in the same stream.


## Link the 300 original blocks after 24,580 to the block ending at 32,803

Build the earlier proof modules as above. Regenerate the standalone
frontier under a separate namespace so that it can be imported with
the original singleton segment. The published equivalence record lists
each source-name substitution and the identical budget and witness inputs.

```bash
python3 -B "$record/generate_chunk0.py" "$records" "$scratch/seventh-slice" \
  --lo 24580 --hi 32771 --module-prefix Chunk0After24580 \
  > "$scratch/seventh-generation.json"

python3 -B "$record/generate_chunk0.py" "$records" "$scratch/frontier-32803-link" \
  --lo 32771 --hi 32803 --module-prefix Chunk0Frontier32803 --mask-only \
  > "$scratch/frontier-link-generation.json"

python3 "$record/replay_segment.py" "$scratch" "$scratch/low" "$scratch/frontier-32803-link" \
  "$scratch/frontier-link-build" --bin "$lean_bin" --lls "$lls_checkout" \
  --support "$scratch/segment" --module-prefix Chunk0Frontier32803 --jobs 1 --build-only

python3 "$record/replay_segment.py" "$scratch" "$scratch/low" "$scratch/seventh-slice" \
  "$scratch/seventh-receipts" --bin "$lean_bin" --lls "$lls_checkout" \
  --support "$scratch/segment" --support "$scratch/frontier-32803-link" \
  --module-prefix Chunk0After24580 --jobs 2 --conron-jobs 2 \
  --linked-segment "$record/Chunk0Linked32803.lean"

python3 "$record/replay_segment.py" "$scratch" "$scratch/low" "$scratch/seventh-slice" \
  "$scratch/seventh-composition-receipts" --bin "$lean_bin" --lls "$lls_checkout" \
  --support "$scratch/sixth-slice" --support "$scratch/fifth-slice" --support "$scratch/fourth-slice" \
  --support "$scratch/third-slice" --support "$scratch/next-slice" --support "$scratch/segment" \
  --support "$scratch/even-order" --support "$scratch/frontier-32803-link" \
  --composition-only --composition-file "$record/Chunk0SeventhComposition.lean"

python3 -B "$record/generate_chunk0.py" "$records" "$scratch/seventh-survey" \
  --lo 24580 --hi 32771 --survey-only --baseline-csv-dir "$record/claude/survey"
```

The linked export checks 301 original blocks, comprising 300 new blocks
and the previously verified frontier. Its stream audit lists the six selected
proofs. The link audit identifies the supporting proof bodies of each
segment and the frontier reduction in the same stream.


## Certify the 420 original blocks and replay the composed prefix through 49,169

Build the supporting modules and the previous compositions, including
the verified frontier, using the preceding commands. The compact build
through 1,024 must also have produced `Chunk0AlternateLow.olean`. Use the output
directories of those builds as support paths. This run exports eight
proofs together. Six concern the new segment and two compose it with
the prefix through 32,803.

Use the published, default-generated `$scratch/segment` before any
directory with the historical all-mask module. Lean resolves module
names by search-path order. Both versions prove the same local statement
at 1,038, and only the published order-certificate version fits the
recorded verified con-ron reduction limit in this export.

```bash
python3 -B "$record/generate_chunk0.py" "$records" "$scratch/eighth-slice" \
  --lo 32803 --hi 49169 --module-prefix Chunk0After32803 \
  > "$scratch/eighth-slice-generation.json"

python3 -B "$record/generate_chunk0.py" "$records" "$scratch/eighth-survey" \
  --lo 32803 --hi 49169 --survey-only --baseline-csv-dir "$record/claude/survey"

python3 -B "$record/replay_segment.py" "$scratch" "$scratch/low" "$scratch/eighth-slice" \
  "$scratch/eighth-receipts" --bin "$lean_bin" --lls "$lls_checkout" \
  --support "$scratch/segment" --support "$scratch/next-slice" \
  --support "$scratch/third-slice" --support "$scratch/fourth-slice" \
  --support "$scratch/fifth-slice" --support "$scratch/sixth-slice" \
  --support "$scratch/seventh-slice" --support "$scratch/frontier-32803-link" \
  --support "$scratch/even-order" --support "$scratch/compact-low" \
  --module-prefix Chunk0After32803 --jobs 2 --conron-jobs 2 \
  --composition-file "$record/Chunk0EighthComposition.lean" \
  --export-root FM06.Chunk0.chunk0_iff_tail49169 \
  --export-root FM06.Chunk0.good2_below49169

python3 -B "$record/audit_stream.py" "$scratch/eighth-slice/chunk0_segment.ndjson" \
  "$scratch/eighth-receipts/export_segment.json"
```

Compare the regenerated inputs with `eighth-slice/regeneration.json`
and the export with the exact SHA-256 in
`evidence/eighth-slice/export_segment.json`. The source build prints the
theorem types and axiom closures for both the direct link and the
composition with the compact proof below 1,024. The stream audit identifies
all eight proof bodies and the three serialized axioms. The checker receipts
record exit status and wall time, and the verified con-ron log records the
final declaration count for this same stream.


## Certify 298 original blocks and replay the prefix through 65,595

Use the published default-generated segment in `$scratch/segment`
before any cached all-mask support. Keep the compiled compact composition
from the successful preceding run. Keep its directory ahead of any
earlier direct `Chunk0EighthComposition.olean` with the same module name.

```bash
python3 -B "$record/generate_chunk0.py" "$records" "$scratch/ninth-slice" \
  --lo 49169 --hi 65595 --module-prefix Chunk0After49169 \
  > "$scratch/ninth-slice-generation.json"

python3 -B "$record/generate_chunk0.py" "$records" "$scratch/ninth-survey" \
  --lo 49169 --hi 65595 --survey-only --baseline-csv-dir "$record/claude/survey"

python3 -B "$record/replay_segment.py" "$scratch" "$scratch/low" "$scratch/ninth-slice" \
  "$scratch/ninth-receipts" --bin "$lean_bin" --lls "$lls_checkout" \
  --support "$scratch/segment" --support "$scratch/eighth-slice" \
  --support "$scratch/next-slice" --support "$scratch/third-slice" \
  --support "$scratch/fourth-slice" --support "$scratch/fifth-slice" \
  --support "$scratch/sixth-slice" --support "$scratch/seventh-slice" \
  --support "$scratch/frontier-32803-link" --support "$scratch/even-order" \
  --support "$scratch/compact-low" --module-prefix Chunk0After49169 \
  --jobs 2 --conron-jobs 2 --composition-file "$record/Chunk0NinthComposition.lean" \
  --export-root FM06.Chunk0.chunk0_iff_tail65595 \
  --export-root FM06.Chunk0.good2_below65595

python3 -B "$record/audit_stream.py" "$scratch/ninth-slice/chunk0_segment.ndjson" \
  "$scratch/ninth-receipts/export_segment.json"
```

The stream audit requires the six interval roots and the two prefix roots
with proof bodies. Compare the digest with the export receipt and the
regeneration hashes with `ninth-slice/regeneration.json`. The link audit
locates both prefix theorems through 49,169 and the checkpoint proof at
53,760 and the order proof at 55,902 in the serialized stream.


## Certify 418 original blocks and replay the prefix through 98,385

Use the published default-generated segment in `$scratch/segment`
before any cached all-mask support. Keep the compiled compact composition
from the successful preceding run. Keep its directory ahead of any
earlier direct `Chunk0EighthComposition.olean` with the same module name.

```bash
python3 -B "$record/generate_chunk0.py" "$records" "$scratch/tenth-slice" \
  --lo 65595 --hi 98385 --module-prefix Chunk0After65595 \
  > "$scratch/tenth-slice-generation.json"

python3 -B "$record/generate_chunk0.py" "$records" "$scratch/tenth-survey" \
  --lo 65595 --hi 98385 --survey-only --baseline-csv-dir "$record/claude/survey"

python3 -B "$record/replay_segment.py" "$scratch" "$scratch/low" "$scratch/tenth-slice" \
  "$scratch/tenth-receipts" --bin "$lean_bin" --lls "$lls_checkout" \
  --support "$scratch/segment" --support "$scratch/ninth-slice" --support "$scratch/eighth-slice" \
  --support "$scratch/next-slice" --support "$scratch/third-slice" \
  --support "$scratch/fourth-slice" --support "$scratch/fifth-slice" \
  --support "$scratch/sixth-slice" --support "$scratch/seventh-slice" \
  --support "$scratch/frontier-32803-link" --support "$scratch/even-order" \
  --support "$scratch/compact-low" --module-prefix Chunk0After65595 \
  --jobs 2 --conron-jobs 2 --composition-file "$record/Chunk0TenthComposition.lean" \
  --export-root FM06.Chunk0.chunk0_iff_tail98385 \
  --export-root FM06.Chunk0.good2_below98385

python3 -B "$record/audit_stream.py" "$scratch/tenth-slice/chunk0_segment.ndjson" \
  "$scratch/tenth-receipts/export_segment.json"
```

The stream audit requires the six interval roots and the two prefix roots
with proof bodies. Compare the digest with the export receipt and the
regeneration hashes with `tenth-slice/regeneration.json`. The link audit
locates both prefix theorems through 65,595 and the order proofs at
65,910, 72,030 and 79,860 in the serialized stream.


## Certify 237 blocks and link the previously verified dense interval

Use the published default-generated segment before any cached all-mask
support. Prepare the prior compact composition and the previously verified
`$scratch/dense` directory as recorded above. The dense source inputs
are hash-checked in `eleventh-slice/proof-selection.json`.

```bash
python3 -B "$record/generate_chunk0.py" "$records" "$scratch/eleventh-slice" \
  --lo 98385 --hi 123861 --module-prefix Chunk0After98385 --reuse-even-probes \
  > "$scratch/eleventh-generation.json"

python3 -B "$record/generate_chunk0.py" "$records" "$scratch/eleventh-survey" \
  --lo 98385 --hi 123861 --survey-only --baseline-csv-dir "$record/claude/survey"

python3 -B "$record/replay_segment.py" "$scratch" "$scratch/low" "$scratch/eleventh-slice" \
  "$scratch/eleventh-receipts" --bin "$lean_bin" --lls "$lls_checkout" \
  --support "$scratch/segment" --support "$scratch/dense" \
  --support "$scratch/tenth-slice" --support "$scratch/ninth-slice" \
  --support "$scratch/eighth-slice" --support "$scratch/next-slice" \
  --support "$scratch/third-slice" --support "$scratch/fourth-slice" \
  --support "$scratch/fifth-slice" --support "$scratch/sixth-slice" \
  --support "$scratch/seventh-slice" --support "$scratch/frontier-32803-link" \
  --support "$scratch/even-order" --support "$scratch/compact-low" \
  --module-prefix Chunk0After98385 --jobs 2 --conron-jobs 2 \
  --composition-file "$record/Chunk0EleventhComposition.lean" \
  --export-root FM06.Chunk0.chunk0_iff_tail126539 \
  --export-root FM06.Chunk0.good2_below126539
```

The eight-root export includes the six interval roots and the two
composed prefix roots. The link audit locates the order and fallback
proofs at 107,520, the intermediate prefix at 123,861, and the dense
coverage and tail-reduction theorems. To reproduce the generated
proof-structure comparison, also generate the same interval and
module prefix into a separate directory without `--reuse-even-probes`.
Compare the resulting digests with `eleventh-slice/proof-selection.json`.
The recorded default build stopped before export.

## Close the original chunk-0 equality

Keep the prior compositions in the individual build directories used
above. In particular, `third-slice` must contain `Chunk0ThirdComposition`,
`fourth-slice` must contain `Chunk0FourthComposition`, and
`frontier-32803-link` must contain `Chunk0Frontier32803Segment`. Put the
verified order-based `segment` ahead of any historical all-mask directory.
The `eighth-slice` directory must resolve the published compact
`Chunk0EighthComposition`. If keeping the direct composition in a
separate directory, give the compact build directory precedence.

```bash
python3 -B "$record/generate_chunk0.py" "$records" "$scratch/twelfth-slice" \
  --lo 126539 --hi 131072 --module-prefix Chunk0After126539 \
  > "$scratch/twelfth-generation.json"

python3 -B "$record/generate_chunk0.py" "$records" "$scratch/twelfth-survey" \
  --lo 126539 --hi 131072 --survey-only --baseline-csv-dir "$record/claude/survey"

supports=()
for directory in eleventh-slice dense tenth-slice ninth-slice eighth-slice \
    next-slice third-slice fourth-slice fifth-slice sixth-slice seventh-slice \
    frontier-32803-link even-order segment compact-low; do
  supports+=(--support "$scratch/$directory")
done

proof_support=()
for theorem in \
    FM06.Chunk0.chunk0_iff_tail126539 \
    FM06.Chunk0.chunk0_iff_tail123861 \
    FM06.Chunk0.chunk0_iff_tail98385 \
    FM06.Chunk0.Alternate.chunk0_iff_tail1024 \
    FM06.Chunk0.chunk0_iff_tail \
    FM06.Chunk0.compact_iff_tail32803 \
    FM06.Chunk0.prefix_blockOK \
    FM06.Lower.C0.Chunk0Dense.peel_tail \
    FM06.OrderWitness.reaches_Q1038_N173 \
    FM06.Chunk0.EvenProbe.Q107520.fallback; do
  proof_support+=(--support-proof "$theorem")
done

python3 -B "$record/replay_segment.py" "$scratch" "$scratch/low" "$scratch/twelfth-slice" \
  "$scratch/twelfth-receipts" --bin "$lean_bin" --lls "$lls_checkout" \
  "${supports[@]}" --module-prefix Chunk0After126539 --jobs 2 --conron-jobs 2 --parallel-checkers \
  --composition-file "$record/Chunk0Closure.lean" \
  --export-root FM06.Chunk0.chunk0_checked \
  --export-root FM06.Chunk0.good2_below131072 "${proof_support[@]}"

python3 -B "$record/audit_stream.py" "$scratch/twelfth-slice/chunk0_segment.ndjson" \
  "$scratch/twelfth-receipts/export_segment.json" "${proof_support[@]}"
```

The independent local-enumeration control checks all 212 witness
stages and runs a negative control at the largest factor. Run

```bash
python3 -B "$record/audit_tail_words.py" "$scratch/twelfth-slice/Chunk0After126539Lift00.json"
```

Compare regeneration digests with `twelfth-slice/regeneration.json`. The
two closure roots prove the original Boolean equality and its quantified
soundness. The other six roots certify the final tranche. Compare the
stream digest when reproducing with the recorded trust base, support
proofs and exporter. When bytes differ, check the selected proof bodies,
record the new hash and obtain both terminal verdicts for that stream.

## Substitute the certificate into conditional Bach and Miller

Prepare the published chunks 4–14 source builds in the main
[reproduction guide](../../reproduction/README.md#certificate-replay).
The chunk 4 build supplies `LowerConsumers4.olean` for the same-session
before/after audit and `LowerGrouped4.olean` for the finite join. Use the
same absolute build directories as in that guide. With the previous
shell variables still set, run

```bash
python3 -B "$record/replay_consumers.py" "$scratch/chunk0-consumers" \
  --bin "$lean_bin" --lls "$lls_checkout" \
  --support "$scratch/twelfth-slice" --support "$scratch/low" "${supports[@]}" \
  --support /tmp/fm06-public-chunk4 --support "$FM06_LOWER_BUILD" \
  --support "$FM06_CHUNK11_BUILD" --support "$FM06_CHUNK12_BUILD" \
  --support "$FM06_CHUNK13_BUILD" --support "$FM06_CHUNK14_BUILD"
```

This driver checks the exact old and new axiom sets, exports both
conditional declarations, and checks the serialized axiom inventory.
Verified con-ron must decline at the first remaining native axiom
(chunk 1, exit 2). The Lean default kernel checks the proof relative to
the declared axioms. The chunk 0 stream above expects exit 0 from both
checkers.
