#!/usr/bin/env python3
"""Restore and byte-verify a prepared public Lean runtime from an Actions ZIP."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import sys
import tarfile
import zipfile
import zstandard


def main():
    source, dest = Path(sys.argv[1]), Path(sys.argv[2])
    expected_run, expected_commit = int(sys.argv[3]), sys.argv[4]
    archive = source / 'reconstructed-runtime.zip'
    meta = json.loads((source / 'ENVIRONMENT.json').read_text())
    parts = json.loads((source / 'PARTS.json').read_text())
    full_digest = hashlib.sha256(); full_bytes = 0
    with zipfile.ZipFile(archive, 'w', compression=zipfile.ZIP_STORED, allowZip64=True) as outer:
        outer.write(source / 'ENVIRONMENT.json', 'ENVIRONMENT.json')
        with outer.open(meta['artifact_archive'], 'w', force_zip64=True) as target:
            for index, record in enumerate(parts['parts']):
                if record['name'] != f'part-{index:02d}.bin':
                    raise ValueError('unexpected part order/name')
                path = source / record['name']; digest = hashlib.sha256(); size = 0
                with path.open('rb') as stream:
                    while data := stream.read(4 * 1024**2):
                        digest.update(data); full_digest.update(data); target.write(data); size += len(data)
                if size != record['bytes'] or digest.hexdigest() != record['sha256']:
                    raise ValueError('part identity mismatch')
                full_bytes += size
    if full_bytes != meta['archive_bytes'] or full_digest.hexdigest() != meta['archive_sha256']:
        raise ValueError('reconstructed inner archive mismatch')
    if parts['source_bytes'] != full_bytes or parts['source_sha256'] != full_digest.hexdigest():
        raise ValueError('part manifest mismatch')
    if dest.exists():
        raise ValueError('new extraction directory required')
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        if len(names) != len(set(names)):
            raise ValueError('duplicate ZIP member')
        manifest = json.loads(z.read('ENVIRONMENT.json'))
        if manifest['status'] != 'PREPARED' or manifest['workflow_run'] != expected_run:
            raise ValueError('unexpected environment run/status')
        if manifest['source_commit'] != expected_commit:
            raise ValueError('unexpected source commit')
        if manifest['lake_manifest'] != json.loads(Path('w09-next-20261210/accepted/analytic/lake-manifest.json').read_text()):
            raise ValueError('dependency manifest differs')
        if manifest['uncompressed_bytes'] > 13 * 1024**3:
            raise ValueError('uncompressed budget exceeded')
        inner = manifest['artifact_archive']
        if z.getinfo(inner).file_size != manifest['archive_bytes']:
            raise ValueError('compressed payload size mismatch')
        with z.open(inner) as stream:
            if hashlib.file_digest(stream, 'sha256').hexdigest() != manifest['archive_sha256']:
                raise ValueError('compressed payload SHA256 mismatch')
        expected = manifest['files']
        dest.mkdir(parents=True)
        seen, size = set(), 0
        with z.open(inner) as compressed, zstandard.ZstdDecompressor().stream_reader(compressed) as decompressed:
            with tarfile.open(fileobj=decompressed, mode='r|') as tar:
                for member in tar:
                    p = PurePosixPath(member.name)
                    if p.is_absolute() or '..' in p.parts or '\\' in member.name or not member.isfile():
                        raise ValueError('unsafe runtime member: ' + member.name)
                    if member.name in seen or member.name not in expected:
                        raise ValueError('duplicate/unexpected runtime member: ' + member.name)
                    record = expected[member.name]
                    if member.size != record['bytes']:
                        raise ValueError('member size mismatch: ' + member.name)
                    target = dest / member.name
                    target.parent.mkdir(parents=True, exist_ok=True)
                    digest = hashlib.sha256()
                    with tar.extractfile(member) as source, target.open('wb') as output:
                        while data := source.read(4 * 1024**2):
                            output.write(data); digest.update(data)
                    if digest.hexdigest() != record['sha256']:
                        raise ValueError('member hash mismatch: ' + member.name)
                    os.chmod(target, record['mode'] & 0o777)
                    seen.add(member.name); size += member.size
        if seen != set(expected) or size != manifest['uncompressed_bytes']:
            raise ValueError('incomplete runtime archive')
        (dest / 'ENVIRONMENT.json').write_text(json.dumps(manifest, indent=2) + '\n')
        receipt = {'status': 'VERIFIED', 'scope': 'runtime custody only; no theorem acceptance',
                   'files': len(seen), 'bytes': size, 'source_run': manifest['workflow_run'],
                   'source_commit': manifest['source_commit'],
                   'lean_binary_sha256': expected['toolchain/bin/lean']['sha256'],
                   'locally_reconstructed_outer_zip_sha256': hashlib.file_digest(archive.open('rb'), 'sha256').hexdigest()}
        (dest / 'LOCAL-RESTORE.json').write_text(json.dumps(receipt, indent=2) + '\n')
        print(json.dumps(receipt))


if __name__ == '__main__':
    main()
