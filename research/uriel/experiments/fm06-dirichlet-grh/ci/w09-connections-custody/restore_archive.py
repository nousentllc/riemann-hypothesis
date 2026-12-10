#!/usr/bin/env python3
"""Join the exact preserved ZIP parts without automatically extracting them."""
import hashlib
import json
from pathlib import Path
import sys

manifest = Path(sys.argv[1]).resolve()
record = json.loads(manifest.read_text())
target = Path(sys.argv[2]).resolve()
if target.exists():
    raise SystemExit('Choose an output path that does not already exist.')
whole = hashlib.sha256()
total = 0
try:
    with target.open('xb') as output:
        for part in record['parts']:
            p = manifest.parent / part['path']
            if p.parent.resolve() != manifest.parent:
                raise ValueError('unsafe part path')
            digest = hashlib.sha256()
            count = 0
            with p.open('rb') as f:
                while b := f.read(1024 * 1024):
                    digest.update(b); whole.update(b); count += len(b); total += len(b)
                    output.write(b)
            if count != part['bytes'] or digest.hexdigest() != part['sha256']:
                raise ValueError('part identity mismatch ' + part['path'])
    if total != record['zip_bytes'] or whole.hexdigest() != record['zip_sha256']:
        raise ValueError('complete archive identity mismatch')
except BaseException:
    target.unlink(missing_ok=True)
    raise
print(json.dumps({'status': 'PASS', 'archive': str(target), 'bytes': total, 'sha256': whole.hexdigest()}))
