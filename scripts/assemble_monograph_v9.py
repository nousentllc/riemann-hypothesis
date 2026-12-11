#!/usr/bin/env python3
"""Assemble the one frozen v9 archive from checked repository transport parts.

No network access, extraction, subprocesses, arbitrary output paths, scientific
execution or publication action. The final name, length and hash are fixed here.
"""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import tempfile
from zipfile import BadZipFile, ZipFile

ROOT = Path(__file__).resolve().parents[1]
DESTINATION = ROOT / 'research/uriel/experiments/fm06-dirichlet-grh/reports/connected-edition-evidence-linked'
TRANSFER = DESTINATION / 'v9-transfer'
ARCHIVE_NAME = 'The-Finite-Proof-and-the-Open-Premise-v9.zip'
EXPECTED_SIZE = 28254054
EXPECTED_SHA256 = '0a3f97a8b64500c506d9e40851b6925515ba5fb203fe7256a1df5cd8b7dc88ae'
PART_LIMIT = 9 * 1024 * 1024
BLOCK = 1024 * 1024


def require(condition, message):
    if not condition:
        raise ValueError(message)


def file_required(path):
    require(path.is_file() and not path.is_symlink(), f'Expected regular file: {path.name}')
    require(path.resolve().is_relative_to(ROOT), f'File escapes repository: {path.name}')
    return path


def member_name(raw):
    require(isinstance(raw, str), 'ZIP path is not text')
    while raw.startswith('./'):
        raw = raw[2:]
    require(bool(raw) and not raw.startswith('/') and '\\' not in raw and '\x00' not in raw,
            f'Invalid ZIP member name: {raw!r}')
    require(not any(p in ('', '.', '..') for p in raw.split('/')), f'Unsafe ZIP path: {raw!r}')
    return PurePosixPath(raw).as_posix()


def validate_archive(path):
    """Read every member fully: ZIP CRC and internal SHA-256 must both pass."""
    with ZipFile(path) as archive:
        files, all_names = {}, set()
        for info in archive.infolist():
            name = member_name(info.filename.rstrip('/'))
            require(name not in all_names, f'Duplicate ZIP member: {name}')
            all_names.add(name)
            require(not stat.S_ISLNK(info.external_attr >> 16), f'ZIP symlink: {name}')
            require(not info.flag_bits & 1, f'Encrypted ZIP member: {name}')
            if not info.is_dir():
                files[name] = info
        require('SHA256SUMS' in files, 'ZIP has no root SHA256SUMS')
        manifest_bytes = archive.read(files['SHA256SUMS'])
        expected = {}
        for number, line in enumerate(manifest_bytes.decode('utf-8').splitlines(), 1):
            require(bool(line), f'Empty manifest line {number}')
            match = re.fullmatch(r'([0-9a-fA-F]{64}) [ *](.+)', line)
            require(match is not None, f'Malformed manifest line {number}')
            name = member_name(match.group(2))
            require(name != 'SHA256SUMS' and name not in expected,
                    f'Duplicate or self-referencing checksum: {name}')
            expected[name] = match.group(1).lower()
        require(bool(expected), 'Empty internal SHA256SUMS')
        require(set(expected) == set(files) - {'SHA256SUMS'},
                'Internal SHA256SUMS does not cover exactly every regular ZIP member except itself')
        for name, digest in expected.items():
            got = hashlib.sha256()
            with archive.open(files[name]) as stream:
                for block in iter(lambda: stream.read(BLOCK), b''):
                    got.update(block)
            require(got.hexdigest() == digest, f'Internal SHA-256 mismatch: {name}')
        return {'zip_regular_members': len(files), 'internal_manifest_entries': len(expected),
                'internal_manifest_sha256': hashlib.sha256(manifest_bytes).hexdigest(),
                'uncompressed_bytes': sum(info.file_size for info in files.values()),
                'all_member_crc_and_sha256_verified': True}


def main():
    require(DESTINATION.is_dir() and TRANSFER.is_dir(), 'Fixed transport directory is missing')
    require(not DESTINATION.is_symlink() and not TRANSFER.is_symlink(), 'Transport directories must not be symlinks')
    target = DESTINATION / ARCHIVE_NAME
    require(not target.is_symlink(), 'Fixed archive target must not be a symlink')
    manifest = json.loads(file_required(TRANSFER / 'manifest.json').read_text(encoding='utf-8'))
    require(isinstance(manifest, dict), 'Transport manifest must be an object')
    require(manifest.get('archive_name') == ARCHIVE_NAME, 'Archive name differs from the fixed target')
    require(manifest.get('size_bytes') == EXPECTED_SIZE, 'Archive length differs from the frozen release')
    require(manifest.get('sha256') == EXPECTED_SHA256, 'Archive hash differs from the frozen release')
    parts = manifest.get('parts')
    require(isinstance(parts, list) and bool(parts), 'Transport parts must be a nonempty list')
    require(all(isinstance(p, dict) for p in parts), 'Each transport part must be an object')
    require(all(type(p.get('order')) is int for p in parts), 'Part orders must be integers')
    parts = sorted(parts, key=lambda p: p['order'])
    require([p['order'] for p in parts] == list(range(len(parts))), 'Part orders must be unique and contiguous from zero')
    for index, part in enumerate(parts):
        require(part.get('path') == f'part-{index:03d}.bin', 'Part name does not match its fixed order')
        require(type(part.get('size_bytes')) is int and 0 < part['size_bytes'] <= PART_LIMIT,
                f'Invalid part length: {part["path"]}')
        require(re.fullmatch(r'[0-9a-f]{64}', part.get('sha256', '')) is not None,
                f'Invalid part SHA-256: {part["path"]}')
        require(re.fullmatch(r'[0-9a-f]{40}', part.get('git_blob_sha', '')) is not None,
                f'Invalid Git blob ID: {part["path"]}')
    require(sum(p['size_bytes'] for p in parts) == EXPECTED_SIZE, 'Part lengths do not sum to the fixed archive length')
    temporary = None
    try:
        with tempfile.NamedTemporaryFile(dir=DESTINATION, prefix='.v9-assembly-', suffix='.zip', delete=False) as output:
            temporary = Path(output.name)
            whole, total = hashlib.sha256(), 0
            for part in parts:
                path = file_required(TRANSFER / part['path'])
                require(path.stat().st_size == part['size_bytes'], f'Part size mismatch: {part["path"]}')
                digest = hashlib.sha256()
                git_blob = hashlib.sha1(f'blob {part["size_bytes"]}\0'.encode('ascii'))
                count = 0
                with path.open('rb') as source:
                    for block in iter(lambda: source.read(BLOCK), b''):
                        output.write(block)
                        digest.update(block)
                        git_blob.update(block)
                        whole.update(block)
                        count += len(block)
                require(count == part['size_bytes'], f'Part changed during read: {part["path"]}')
                require(digest.hexdigest() == part['sha256'], f'Part SHA-256 mismatch: {part["path"]}')
                require(git_blob.hexdigest() == part['git_blob_sha'], f'Part Git blob mismatch: {part["path"]}')
                total += count
            output.flush()
            os.fsync(output.fileno())
        require(total == EXPECTED_SIZE and temporary.stat().st_size == EXPECTED_SIZE,
                'Assembled archive size mismatch')
        require(whole.hexdigest() == EXPECTED_SHA256, 'Assembled archive SHA-256 mismatch')
        checks = validate_archive(temporary)
        temporary.chmod(0o644)
        os.replace(temporary, target)
        temporary = None
        print(json.dumps({'passed': True, 'archive': target.relative_to(ROOT).as_posix(),
                          'size_bytes': total, 'sha256': whole.hexdigest(), 'parts_verified': len(parts),
                          **checks, 'scope': 'Transport reconstruction and exact file integrity only; no new scientific replay.'}, indent=2))
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, TypeError, KeyError, BadZipFile, RuntimeError, EOFError) as exc:
        print(f'Archive assembly failed: {exc}', file=sys.stderr)
        raise SystemExit(1)
