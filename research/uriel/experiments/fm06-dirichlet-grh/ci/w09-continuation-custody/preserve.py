#!/usr/bin/env python3
"""Preserve exact known proof artifacts in Git, with bounded ZIP parts."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import zipfile

REPO = 'nousentllc/riemann-hypothesis'
PART_BYTES = 64 * 1024 * 1024
SOURCES = [
    ('tail', 48526813646, 16397505967, 3407047,
     'af564ae72fc883f49b3e7198c19a81069a30198d19c22e12af66e703954f70e7',
     'ad7e7a980071f8b43977684e4ad2278b9a289cbf'),
    ('cleanup-initial', 48527344449, 16397636147, 9494,
     '59add18ddb8cf7bfc858c4d68a4fbecfceefe4a2feff8122aa46811cdb2ec67a',
     '059f39f2d1258b0ef053e53a791576855f09a954'),
    ('cleanup-corrected', 48528339887, 16397681774, 9223,
     '9ceb009bbd969d96026f10090f454cd7077676263e603893c489ed8910119be5',
     'e84d764d6a9e6862605325618db32477393b986b'),
    ('small-replay', 48528340023, 16398486779, 33001616,
     '9a291c9e72ac62b28b623b64b84e0ac5b9fb7658a41723f547273bc8f2a4b18a',
     'e84d764d6a9e6862605325618db32477393b986b'),
    ('lls-source-recovery', 48528340139, 16398402114, 222376,
     'fed7498514e5ee582449dd06a8cd7177a31699e7e7f767ad1299b00e79814939',
     'e84d764d6a9e6862605325618db32477393b986b'),
    ('million-export', 48485977874, 16390965062, 225715427,
     'cf0c8f003f209e6def6802b6e09f58f27621c39dd915894638c8f46c4dfabdf3',
     '42d0131c68cae1c06878340caf1fd48a2dc91d84'),
]
SELECTED = {
    'tail': ['verdict.json', 'kernel.log', 'targets.txt', 'W09TailAdapter-resource.log',
             'W09SharpAssembly-resource.log', 'lean-version.log'],
    'cleanup-initial': ['unit-tests.log', 'unit-tests-optimized.log', 'linux-tests.log'],
    'cleanup-corrected': ['unit-tests.log', 'unit-tests-optimized.log', 'linux-tests.log'],
    'small-replay': ['tail-small-replay/REPLAY-VERDICT.txt', 'tail-small-replay/export-inventory.json',
        'tail-small-replay/roots.txt', 'tail-small-replay/export.sha256', 'tail-small-replay/input.sha256',
        'tail-small-replay/stock.log', 'tail-small-replay/stock.time', 'tail-small-replay/con-ron.log',
        'tail-small-replay/con-ron.time', 'tail-small-replay/export.time',
        'checker-build/con-ron-build.sha256', 'checker-build/rustc-version.txt',
        'checker-build/cargo-version.txt', 'checker-build/con-ron-source/commit.txt'],
    'lls-source-recovery': ['recovery.json'],
    'million-export': ['replay/export-inventory.json', 'replay/export.sha256',
                       'replay/export.time', 'replay/stock.log', 'replay/stock.time'],
}

def require(ok, message):
    if not ok:
        raise ValueError(message)

def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def main():
    out, temp = map(Path, sys.argv[1:3])
    require(os.environ['GITHUB_REPOSITORY'] == REPO, 'repository mismatch')
    out.mkdir(parents=True, exist_ok=True)
    temp.mkdir(parents=True, exist_ok=True)
    records = []
    for label, run, artifact, size, expected, head in SOURCES:
        meta = json.loads(subprocess.check_output(['gh', 'api', f'repos/{REPO}/actions/artifacts/{artifact}']))
        require(meta['id'] == artifact and meta['size_in_bytes'] == size
                and meta['digest'] == 'sha256:' + expected and not meta['expired']
                and meta['workflow_run']['id'] == run and meta['workflow_run']['head_sha'] == head,
                'artifact identity mismatch ' + label)
        archive = temp / f'{artifact}.zip'
        headers = f"Authorization: Bearer {os.environ['GH_TOKEN']}\nAccept: application/vnd.github+json\n"
        subprocess.run(['curl', '--retry', '3', '--fail', '--silent', '--show-error', '--location',
                        '--header', '@-', '--output', str(archive),
                        f'https://api.github.com/repos/{REPO}/actions/artifacts/{artifact}/zip'],
                       input=headers.encode(), check=True)
        require(archive.stat().st_size == size and digest(archive) == expected, 'ZIP identity ' + label)
        dest = out / label
        dest.mkdir(parents=True, exist_ok=True)
        parts = []
        with archive.open('rb') as f:
            index = 0
            while data := f.read(PART_BYTES):
                index += 1
                name = f'artifact-{artifact}.zip' if size <= PART_BYTES else f'artifact-{artifact}.zip.part{index:03d}'
                target = dest / name
                require(not target.exists() or target.read_bytes() == data, 'existing preserved bytes differ')
                target.write_bytes(data)
                parts.append({'path': name, 'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()})
        with zipfile.ZipFile(archive) as z:
            require(len(z.namelist()) == len(set(z.namelist())) and z.testzip() is None, 'ZIP CRC or duplicate')
            selected = []
            for name in SELECTED[label]:
                if name not in z.namelist():
                    # An absent cancellation receipt is evidence, not a reason
                    # to invent or silently replace that receipt.
                    selected.append({'archive_member': name, 'status': 'ABSENT'})
                    continue
                data = z.read(name)
                target = dest / 'selected' / name
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
                selected.append({'archive_member': name, 'status': 'COPIED',
                                 'sha256': hashlib.sha256(data).hexdigest(), 'bytes': len(data)})
        record = {'label': label, 'source_run': run, 'source_head': head,
                  'artifact_id': artifact, 'zip_bytes': size, 'zip_sha256': expected,
                  'zip_crc': 'PASS', 'parts': parts, 'selected_receipts': selected,
                  'scope': 'Exact artifact custody only; scientific acceptance is stated in the study report.'}
        (dest / 'ARCHIVE.json').write_text(json.dumps(record, indent=2) + '\n')
        records.append(record)
        archive.unlink()
        print(json.dumps({'label': label, 'artifact_id': artifact, 'bytes': size, 'parts': len(parts), 'status': 'PRESERVED'}), flush=True)
    (out / 'CUSTODY.json').write_text(json.dumps({'repository': REPO, 'archives': records}, indent=2) + '\n')
    lines = []
    for p in sorted(out.rglob('*')):
        if p.is_file() and p.name != 'CUSTODY-SHA256SUMS':
            lines.append(digest(p) + '  ' + str(p.relative_to(out)))
    (out / 'CUSTODY-SHA256SUMS').write_text('\n'.join(lines) + '\n')

if __name__ == '__main__':
    main()
