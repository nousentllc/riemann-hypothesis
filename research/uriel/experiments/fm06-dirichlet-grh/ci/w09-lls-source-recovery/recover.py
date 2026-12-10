#!/usr/bin/env python3
"""Recover compatibility source from the exact v8 evidence archive in Git."""
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import stat
import sys
import zipfile

archive, out = map(Path, sys.argv[1:3])
raw = archive.read_bytes()
if hashlib.sha256(raw).hexdigest() != 'e721f48a1a4d30acbee2646225650c95066f9497c5151201c79b7896c6ffc351':
    raise ValueError('v8 archive SHA256 mismatch')
blob = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
if blob != '62cc9f1d49126acccd47fe457d99ccc7a14487fb':
    raise ValueError('v8 archive Git identity mismatch')
out.mkdir(parents=True, exist_ok=True)
with zipfile.ZipFile(io.BytesIO(raw)) as outer:
    members = [n for n in outer.namelist() if n.endswith('/FM06-Short-GRH-Replay-v2.zip')]
    if len(members) != 1:
        raise ValueError('ambiguous shorter-provider archive')
    nested = outer.read(members[0])
inventory, copied, total = [], [], 0
with zipfile.ZipFile(io.BytesIO(nested)) as inner:
    if len(inner.namelist()) != len(set(inner.namelist())) or inner.testzip() is not None:
        raise ValueError('inner ZIP duplicate or CRC failure')
    for entry in inner.infolist():
        p = PurePosixPath(entry.filename)
        if p.is_absolute() or '..' in p.parts or '\\' in entry.filename or stat.S_ISLNK(entry.external_attr >> 16):
            raise ValueError('unsafe inner member')
        inventory.append({'path': entry.filename, 'bytes': entry.file_size})
        if entry.is_dir():
            continue
        selected = p.suffix in {'.lean', '.py', '.sh', '.patch', '.diff', '.md', '.toml', '.json', '.txt', '.zip'} or p.name in {'lean-toolchain', 'SHA256SUMS', 'Makefile'}
        if selected and entry.file_size <= 5 * 1024 * 1024:
            data = inner.read(entry.filename)
            total += len(data)
            if total > 50 * 1024 * 1024:
                raise ValueError('source recovery exceeds 50MiB budget')
            target = out / 'source' / entry.filename
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
            copied.append({'path': 'source/' + entry.filename, 'sha256': hashlib.sha256(data).hexdigest(), 'bytes': len(data)})
receipt = {'status': 'PASS', 'v8_git_blob': blob, 'v8_sha256': hashlib.sha256(raw).hexdigest(),
           'nested_member': members[0], 'nested_sha256': hashlib.sha256(nested).hexdigest(),
           'nested_bytes': len(nested), 'nested_inventory': inventory, 'copied_sources': copied,
           'scope': 'Source recovery only; no theorem or compatibility acceptance.'}
(out / 'recovery.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({'status': 'PASS', 'copied_sources': len(copied), 'bytes': total, 'nested_member': members[0]}))
