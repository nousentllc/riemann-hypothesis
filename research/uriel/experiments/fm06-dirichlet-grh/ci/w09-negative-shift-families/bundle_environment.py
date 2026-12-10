#!/usr/bin/env python3
"""Preserve the exact public Lean runtime/cache for serialized local proof development.

Only the installed release and explicit package sources/build libraries are selected.
Credentials, Git metadata, ambient environment variables, and user files are excluded.
This is environment custody, not a theorem acceptance verdict.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile


def main():
    project, destination = map(lambda p: Path(p).resolve(), sys.argv[1:3])
    destination.mkdir(parents=True, exist_ok=True)
    prefix = Path(subprocess.check_output(['lake', 'env', 'lean', '--print-prefix'], cwd=project, text=True).strip())
    selected = {}

    def select_tree(source, name, predicate=lambda _: True):
        for p in sorted(source.rglob('*')):
            if p.is_file() and predicate(p):
                resolved = p.resolve()
                if not resolved.is_relative_to(source.resolve()):
                    raise ValueError('selected file resolves outside its public package: ' + str(p))
                selected[name + '/' + p.relative_to(source).as_posix()] = resolved

    def runtime_file(p):
        rel = p.relative_to(prefix)
        return (rel.as_posix() in ['bin/lean', 'bin/lake', 'bin/leanchecker'] or
                (rel.parts[0] == 'lib' and ('.so' in p.name or p.suffix in
                 ['.olean', '.private', '.server', '.sig', '.ir'])))
    select_tree(prefix, 'toolchain', runtime_file)
    manifest = json.loads((project / 'lake-manifest.json').read_text())
    for package in manifest['packages']:
        name = package['name']
        root = project / '.lake/packages' / name
        build = root / '.lake/build/lib/lean'
        if build.is_dir():
            select_tree(build, 'packages/' + name + '/.lake/build/lib/lean',
                        lambda p: '.so' in p.name or p.suffix in
                        ['.olean', '.private', '.server', '.sig', '.ir'])
        select_tree(root, 'packages/' + name,
                    lambda p: '.git' not in p.parts and '.lake' not in p.relative_to(root).parts and p.suffix == '.lean')
    for name in ['lake-manifest.json', 'lean-toolchain', 'lakefile.lean', 'lakefile.toml']:
        p = project / name
        if p.is_file():
            selected[name] = p
    total = sum(p.stat().st_size for p in selected.values())
    if total > 13 * 1024 ** 3:
        raise ValueError('portable runtime exceeds explicit 13GiB uncompressed budget: ' + str(total))
    files = {}
    archive = destination / 'lean-environment.tar.zst'
    with archive.open('wb') as sink:
        compressor = subprocess.Popen(['zstd', '-T2', '-3', '--stdout'], stdin=subprocess.PIPE, stdout=sink)
        with tarfile.open(fileobj=compressor.stdin, mode='w|') as tar:
            for name, p in sorted(selected.items()):
                digest = hashlib.file_digest(p.open('rb'), 'sha256').hexdigest()
                info = tar.gettarinfo(str(p), arcname=name)
                info.uid = info.gid = 0
                info.uname = info.gname = ''
                info.mtime = 0
                with p.open('rb') as stream:
                    tar.addfile(info, stream)
                files[name] = {'sha256': digest, 'bytes': p.stat().st_size, 'mode': info.mode}
        compressor.stdin.close()
        if compressor.wait() != 0:
            raise RuntimeError('runtime compression failed')
    version = subprocess.check_output(['lake', 'env', 'lean', '--version'], cwd=project, text=True).strip()
    receipt = {'status': 'PREPARED', 'scope': 'Exact public runtime and cache custody; no new theorem or replay verdict',
               'lean_version': version, 'source_commit': os.environ['GITHUB_SHA'],
               'workflow_run': int(os.environ['GITHUB_RUN_ID']), 'uncompressed_bytes': total,
               'artifact_archive': archive.name, 'archive_bytes': archive.stat().st_size,
               'archive_sha256': hashlib.file_digest(archive.open('rb'), 'sha256').hexdigest(),
               'lake_manifest': manifest, 'files': files}
    (destination / 'ENVIRONMENT.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({k: v for k, v in receipt.items() if k not in ['files', 'lake_manifest']}))


if __name__ == '__main__':
    main()
