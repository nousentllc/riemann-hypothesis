# Verified production custody

Wave A freezes original batch archives from production run 48485480115, source commit
9df5699ca30b30774eaa2a22379af533887532ec. This is a custody operation. It does not
establish full-domain theorem acceptance.

## Entry point

The candidate-branch push trigger for fm06-w14h-production-custody.yml provides the
initial run without requiring default-branch dispatch registration. Re-running all
jobs obtains a new metadata snapshot. A failed-shard rerun retains the earlier
snapshot. Every workflow snapshot remains separately identified.

The read-only plan job tests the selection logic and obtains all attempts for every
batch. It selects only the latest effective successful job and its exact matching
artifact name. A newer failed or running attempt prevents selection of its older
success. Mixed successful attempts across different batches are allowed. Repeated
metadata keys, missing artifacts, inconsistent origins and invalid digests are
rejected. The snapshot includes run, source commit, batch, attempt, job ID, artifact
ID, name, byte size and SHA-256.

Ten shards partition the successful snapshot by batch number modulo ten. They
append unchanged archives to the existing draft release 476198405. An existing
asset with the deterministic name must match exactly. The operation never creates
or publishes a release and never deletes or replaces an asset. Every upload is
downloaded again and checked by length and SHA-256. Draft status is checked before
writes and after completion.

A connection error after an upload may leave an asset present despite a failed
job. A subsequent run finds that deterministic name, requires identical content
and verifies retrieval. It does not overwrite the asset.

Each archive's digest and ZIP CRC are checked along with its fixed partition,
packed-arithmetic acceptance, ten group verdicts, local batch root and 21 compiled
modules. The full internal manifest and source binding audit remains in recover.py
when the files are imported for aggregate checking.

## Acceptance record

Require the plan and all ten custody shards to succeed. Copy the ten exact
CUSTODY_RESULT JSON objects from successful logs into one reviewed JSON array and
retain their source job URLs. Those objects pin each draft manifest's asset ID,
digest, size and shard. The manifests bind the unchanged archive assets. A snapshot
may cover fewer than 100 batches while production continues. Its scope is the
explicit list of successful batches in its manifest.

Re-running the complete workflow preserves all newly successful batches and verifies
already present archives. The ten manifest identities include the custody run and
attempt, so snapshots are append-only.

## Retrieval after Actions retention

Use restore_custody.py with the reviewed ten-element receipt array and a new empty
output directory. It downloads the manifests by ID and checks their trusted
digests before trusting any archive locator. It enforces identical snapshot
coverage across shards, unique archive and job identities, source pins and
original artifact metadata. Then it retrieves each exact ZIP from the private
draft and rechecks its digest, CRC and proof metadata.

This path requires authenticated access that can view the unpublished draft release. In the observed GitHub Actions environment, a contents-read token returned HTTP 403 for the draft metadata. The restoration job therefore has job-scoped contents-write permission, matching the existing custody writer. Its pinned code performs GET requests and local temporary-file operations only. Checkout credentials are not persisted. It has no
dependency on an unexpired Actions download URL. The result remains archival
recovery, without a new kernel result.

## Proof recovery

recover.py imports production_sources.py to select the actual successful attempt.
The full100 guard still requires completed successful production. Each ZIP retains
the original complete inner-manifest, source, partition, axiom and compiled-byte
verification. The recovery receipt records job ID, source attempt, artifact name,
original digest and download origin for every imported batch. No assertion in a
custody receipt substitutes for a Lean proof.

For a fresh CI retrieval test with bounded storage, pass --verify-only. Each ZIP is
retrieved, verified and deleted before the next one. All ten manifests, exact
retrieval hashes, sizes, job and attempt identities, root summaries and the terminal
RESTORE.json remain. The default invocation retains all ZIPs. The 12 offline
restore tests cover both modes and reject digest corruption, duplicate identities,
omitted batches, inconsistent snapshots, wrong shard and attempt, and changed
source pins.


## Completed production coverage

The original producer completed all 100 batch jobs at source 9df5699ca30b30774eaa2a22379af533887532ec. The first preserved snapshot covers 86 batches. The second preserves its exact fourteen-batch complement after terminal production. Separate fresh restorations accepted both snapshots. Together they cover batches 0 through 99 exactly once, with 100 unique original jobs, artifact IDs and release asset IDs. Total original ZIP bytes are 21046042081.

Use [the first receipt array](../../reports/technical/Wave-A-2026-12-10/PRODUCTION-CUSTODY-RECEIPTS.json) and [the second receipt array](../../reports/technical/Wave-A-2026-12-10/PRODUCTION-FINAL-CUSTODY-RECEIPTS.json) in separate restore invocations, each with a new output directory. Each array has ten shard receipts. The two arrays must remain distinct because the restoration helper requires one internally consistent snapshot.

[The full coverage record](../../reports/technical/Wave-A-2026-12-10/CUSTODY-COVERAGE.json) binds both restored summaries to the terminal producer and all original source artifact identities. The adjacent verify_custody_coverage.py checks the stored union without downloading artifacts or importing Lean. The source selection, download, complement and restoration controls passed. Custody closure supplies no aggregate kernel theorem.
