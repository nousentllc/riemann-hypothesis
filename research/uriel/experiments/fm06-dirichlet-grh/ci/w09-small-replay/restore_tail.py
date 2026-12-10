#!/usr/bin/env python3
"""Restore the exact accepted tail objects for a separately measured replay."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import sys
import zipfile

REPO = 'nousentllc/riemann-hypothesis'
RUN = 48526813646
HEAD = 'ad7e7a980071f8b43977684e4ad2278b9a289cbf'
ARTIFACT = 16397505967
SIZE = 3407047
DIGEST = 'af564ae72fc883f49b3e7198c19a81069a30198d19c22e12af66e703954f70e7'
MODULES = ('W09Elementary', 'W09CoefficientLower', 'W09GlobalEnvelope',
           'W09UniformTail', 'W09TailAdapter', 'W09SharpAssembly')

def require(ok, message):
    if not ok:
        raise ValueError(message)

def api(path):
    return json.loads(subprocess.check_output(['gh', 'api', f'repos/{REPO}/{path}']))

def main():
    project, out = map(Path, sys.argv[1:3])
    out.mkdir(parents=True, exist_ok=True)
    require(os.environ['GITHUB_REPOSITORY'] == REPO, 'repository mismatch')
    run = api(f'actions/runs/{RUN}/attempts/1')
    require(run['head_sha'] == HEAD and run['status'] == 'completed'
            and run['conclusion'] == 'success' and run['run_attempt'] == 1,
            'source run not accepted')
    artifact = api(f'actions/artifacts/{ARTIFACT}')
    require(artifact['size_in_bytes'] == SIZE and artifact['digest'] == 'sha256:' + DIGEST
            and artifact['workflow_run']['id'] == RUN
            and artifact['workflow_run']['head_sha'] == HEAD and not artifact['expired'],
            'artifact metadata mismatch')
    archive = out / 'accepted-tail.zip'
    headers = f"Authorization: Bearer {os.environ['GH_TOKEN']}\nAccept: application/vnd.github+json\n"
    subprocess.run(['curl', '--retry', '3', '--fail', '--silent', '--show-error', '--location',
                    '--header', '@-', '--output', str(archive),
                    f'https://api.github.com/repos/{REPO}/actions/artifacts/{ARTIFACT}/zip'],
                   input=headers.encode(), check=True)
    require(archive.stat().st_size == SIZE
            and hashlib.sha256(archive.read_bytes()).hexdigest() == DIGEST, 'archive identity')
    manifest = {}
    with zipfile.ZipFile(archive) as z:
        require(len(z.namelist()) == len(set(z.namelist())), 'duplicate member')
        for entry in z.infolist():
            p = PurePosixPath(entry.filename)
            require(not p.is_absolute() and '..' not in p.parts and '\\' not in entry.filename
                    and not stat.S_ISLNK(entry.external_attr >> 16), 'unsafe member')
        require(z.testzip() is None, 'archive CRC')
        for line in z.read('SHA256SUMS').decode().splitlines():
            match = re.fullmatch(r'([0-9a-f]{64})  (.+)', line)
            require(match is not None and match[2] not in manifest, 'manifest syntax')
            manifest[match[2]] = match[1]
            require(hashlib.sha256(z.read(match[2])).hexdigest() == match[1], 'manifest digest')
        require(len(manifest) == 41, 'manifest inventory')
        verdict = json.loads(z.read('verdict.json'))
        require(verdict['status'] == 'PASS' and len(verdict['roots']) == 8
                and all(set(ax) <= {'propext', 'Classical.choice', 'Quot.sound'}
                        for ax in verdict['roots'].values()), 'accepted target audit')
        for module in MODULES:
            for suffix in ('.lean', '.olean'):
                name = module + suffix
                require(name in manifest, 'required module not manifested')
                (project / name).write_bytes(z.read(name))
        (out / 'accepted-verdict.json').write_bytes(z.read('verdict.json'))
        (out / 'accepted-SHA256SUMS').write_bytes(z.read('SHA256SUMS'))
    receipt = {'status': 'PASS', 'source_run': RUN, 'source_head': HEAD,
               'artifact_id': ARTIFACT, 'zip_sha256': DIGEST, 'zip_bytes': SIZE,
               'manifest_members_verified': len(manifest), 'modules': list(MODULES),
               'scope': 'Exact accepted object restoration; independent replay is a later gate.'}
    (out / 'restoration.json').write_text(json.dumps(receipt, indent=2) + '\n')
    (out / 'source-metadata.json').write_text(json.dumps({'run': run, 'artifact': artifact}, indent=2) + '\n')
    print(json.dumps(receipt))

if __name__ == '__main__':
    main()
