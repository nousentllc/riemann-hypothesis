#!/usr/bin/env python3
"""Preserve exact connection-study artifacts, including retained failed attempts."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import zipfile

REPO = 'nousentllc/riemann-hypothesis'
PART_BYTES = 64 * 1024 * 1024
SOURCES = [('full-composition', 48528784090, 16400026605, 8309662, '7695c5992c9b0d18501b53511e147ec658e74e6bac04ecf07341da0a6f6798b5', '58f2afbdaf05d0d03498ac38f64559a072f4ac03'), ('analytic-attempt1', 48530310104, 16400170201, 48525041, '07555ab9c5fe219c1d93b5353097217aa45ca27c58dfe90b02b997c2efd962fc', '2451cb8332fa5877488ab29cd307f8dbdad1cc41'), ('conductor-attempt1', 48530310104, 16397554096, 56446, 'e1a979b59bd1f390f25b763ab432d8bca47dd68c48218bbe03e0ffb901cb0e1b', '2451cb8332fa5877488ab29cd307f8dbdad1cc41'), ('analytic-attempt2', 48533010352, 16398557795, 48585252, 'd3ea746a63c2a412f385ba0cfb36e8f845150a67a1f36ab689d440915de4ffd2', '2851e7660de9590a56d4ff70ce5ee11be7ca0307'), ('conductor-attempt2', 48533010352, 16399821877, 99292, '84083d4992afe98badaf893bdbfe394f132cb528ff089c9404eba62075bdf6d5', '2851e7660de9590a56d4ff70ce5ee11be7ca0307'), ('analytic-accepted', 48534115645, 16400267409, 48609260, 'f2144d0cb56e2f17ac1011303751d6aba5823911b4598360c0da39014bda9cf0', 'eda88c2b86b05a9ea6a79a5aa2e5e928b45b6bfd'), ('conductor-accepted', 48534115645, 16401190701, 103546, '9cc3c7ef12d4c296678718c8c9e8c12e2413ec70d847fe1c478b22364b805ec1', 'eda88c2b86b05a9ea6a79a5aa2e5e928b45b6bfd'), ('negative-shift-initial', 48544268447, 16404417992, 29257, '1f502887c9536f658b2160144f7b16ad01053b92e3095f545378ee2f120b8257', '14effaa76695af7a001b8efa7e713df8d5e3e70f'), ('negative-shift-accepted', 48544998650, 16404013622, 137434, '28a55185de0090b7acb7dbc0cd49146094709b961e738e0bd49c6041047954d5', 'c68f51eaa16cd322173f6f7a7cae382eb8e3da67')]
SELECTED = {'full-composition': ['verdict.json', 'kernel.log', 'W14WaveBGlobal-resource.log', 'cleanup-receipt.json', 'accepted/production-match.json'], 'analytic-attempt1': ['kernel.log', 'build.log', 'build/summary.json', 'build-resource.log'], 'conductor-attempt1': ['kernel.log', 'resource.log'], 'analytic-attempt2': ['kernel.log', 'build/summary.json', 'build-resource.log'], 'conductor-attempt2': ['kernel.log', 'resource.log'], 'analytic-accepted': ['verdict.json', 'kernel.log', 'build/summary.json', 'build-resource.log', 'lean-version.log', 'prepared-source-inventory.json'], 'conductor-accepted': ['verdict.json', 'kernel.log', 'resource.log', 'lean-version.log'], 'negative-shift-initial': ['kernel.log', 'targets.txt', 'W09NegativeShiftEstimates-resource.log', 'W09NegativeShiftAudit-resource.log', 'verdict.json'], 'negative-shift-accepted': ['kernel.log', 'targets.txt', 'W09NegativeShiftEstimates-resource.log', 'W09NegativeShiftAudit-resource.log', 'verdict.json']}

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
