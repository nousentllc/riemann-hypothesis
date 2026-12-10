#!/usr/bin/env python3
"""Split a verified public runtime into bounded transport artifacts."""
import hashlib
import json
import sys
from pathlib import Path

root = Path(sys.argv[1])
meta = json.loads((root / 'ENVIRONMENT.json').read_text())
source = root / meta['artifact_archive']
if source.stat().st_size != meta['archive_bytes'] or hashlib.file_digest(source.open('rb'), 'sha256').hexdigest() != meta['archive_sha256']:
    raise ValueError('runtime archive identity mismatch')
part_size = 190 * 1024**2
records = []
with source.open('rb') as stream:
    while data := stream.read(part_size):
        index = len(records)
        if index >= 16:
            raise ValueError('runtime exceeds bounded transport capacity')
        name = f'part-{index:02d}.bin'
        (root / name).write_bytes(data)
        records.append({'name': name, 'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()})
result = {'scope': 'transport custody only', 'source_archive': meta['artifact_archive'], 'source_sha256': meta['archive_sha256'], 'source_bytes': meta['archive_bytes'], 'parts': records}
(root / 'PARTS.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'part_count': len(records), 'source_bytes': meta['archive_bytes'], 'source_sha256': meta['archive_sha256']}))
