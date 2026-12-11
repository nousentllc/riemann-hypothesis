# FM-06 exact evidence archive vault

**Custody verified for all ten enumerated archives.** 25 existing base parts and 15 new pack parts match the original expected Git blob identities and sizes. All archive identities and ZIP CRCs were verified by local byte-exact reconstruction; the remote tree was read back separately. The new pack adds only 23,042,674 bytes to the existing 34,984,034-byte base. No scientific data or original ZIP bytes are omitted by this deduplication.

## Restore the originals

From this directory in a checkout of the research branch:

```sh
python3 restore_archives.py --output-dir /path/to/restored
```

The standard-library Python script uses the existing v0.3.0 parts in `../archives/`. It checks every part, whole pack, reconstructed ZIP byte length, SHA-256, Git blob identity and CRC. Omit `--output-dir` for verification only; no differing destination file is overwritten. All nine additional originals and the v0.3.0 base are recreated, including the 53,208,888-byte v0.4.0 source/evidence ZIP, three published specialist packages, v0.3.1 author-review package, Full100 artifact, Batch 2 and weighted-budget ZIPs, and standalone audit. The originals retain their publication/research status.

[Audit and limitations](CUSTODY-AUDIT.md) · [Exact reconstruction manifest](manifest.json) · [Local reconstruction receipt](local-reconstruction.log) · [Machine-readable status](TRANSFER-STATUS.json).

No new proof acceptance or Zenodo release is implied. Large historic million-domain proof data remain pinned separately in the audit rather than copied.
