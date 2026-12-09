"""Verify the sanitized archive and optionally materialize one version for replay."""
import argparse
import hashlib
from pathlib import Path
import shutil


def verify(root):
    manifest = root / 'SHA256SUMS'
    listed = set()
    for line in manifest.read_text().splitlines():
        digest, rel = line.split(maxsplit=1)
        path = root / rel
        assert path.resolve().is_relative_to(root.resolve()), ('link escapes archive', rel)
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, ('hash mismatch', rel)
        assert rel not in listed, ('duplicate manifest entry', rel)
        listed.add(rel)
    actual = {str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and p != manifest}
    assert actual == listed, ('manifest coverage mismatch', sorted(actual ^ listed))
    print(f'PASS: {len(listed)} manifest entries; links resolve within the campaign.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--materialize', choices=['parent-v6', 'specialist-paper-i', 'paper-i-r3', 'w03-w05', 'w04-w06'])
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    verify(root)
    if args.materialize:
        if args.output is None or args.output.exists():
            parser.error('--output must name a new directory')
        shutil.copytree(root / 'versions' / args.materialize, args.output, symlinks=False)
        print(f'Materialized {args.materialize} at {args.output.resolve()}')
    elif args.output:
        parser.error('--output requires --materialize')


if __name__ == '__main__':
    main()
