# Sealed FM-06 source and evidence archive

The complete original ZIP is stored as 25 ordered raw-byte parts to accommodate transfer size limits. These are not independent experiments or additional manuscript versions.

- Original file: `FM06_Companion_Revision_v0.3.0_Source_and_Evidence.zip`
- Bytes: 34,984,034
- SHA-256: `1a79ab1d0db86fad102eecc60092d20d2ca8d2c6b6c64ca04a39c632a4cc9f98`
- Original archive payload inventory: 659 files, all verified locally.

Run `python3 restore_archive.py` from this folder (or use `--output /path/to/output.zip`). The script checks each part's byte length, SHA-256 and Git blob identity, then the complete archive's length, SHA-256 and ZIP CRC. It refuses to overwrite a different existing file.

The original archive includes source, reproduction evidence and historical baselines. Do not expand it into active research retrieval directories.
