"""Check the small range and inputs of the December 5 v2 audit."""
import argparse
import hashlib
import json
from pathlib import Path
from zipfile import ZipFile

from flint import arb, ctx


def digest(data):
    return hashlib.sha256(data).hexdigest()


def records(data, start):
    highest = 0
    for n in range(start, len(data)):
        if data[n] > highest:
            highest = data[n]
            yield n, highest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    args = parser.parse_args()
    ctx.prec = 160
    prefix = 'bach-notes/'
    with ZipFile(args.archive) as archive:
        manifest = archive.read(prefix+'SHA256SUMS').decode().splitlines()
        paths = set()
        for line in manifest:
            expected, rel = line.split('  ./', 1)
            member = prefix+rel
            assert member not in paths and digest(archive.read(member)) == expected
            paths.add(member)
        actual = {p for p in archive.namelist() if not p.endswith('/')}
        assert paths == actual-{prefix+'SHA256SUMS'}
        data = archive.read(prefix+'data/G_upto_10000000.u8')
    # Hash from the separate full C++ CRT and quotient-rank computation.
    assert len(data) == 10000001 and data[:3] == bytes(3)
    assert digest(data) == '112ba04db001786c759d3ee06f1b0dbd287de02fc896408557d0fba0ac4c2fa7'
    full = list(records(data, 3))
    assert full[0] == (3, 2)
    # Between two records the numerator never exceeds the earlier record,
    # while the denominator strictly increases.
    c = 2/arb(3).log()**2
    for n, g in full[1:]:
        assert g/arb(n).log()**2 < c
    later = list(records(data, 10**6))
    winner = (5053620,97)
    assert winner in later
    mid_ratio = winner[1]/arb(winner[0]).log()**2
    for n,g in later:
        if (n,g) != winner:
            assert g/arb(n).log()**2 < mid_ratio
    assert arb('0.40712') < mid_ratio < arb('0.40713')
    print(json.dumps(dict(archive_sha256=digest(args.archive.read_bytes()),
                          manifest_files=len(paths), table_sha256=digest(data),
                          moduli=len(data)-3, records=full, unique_maximum_modulus=3,
                          million_to_ten_million_maximum=dict(modulus=winner[0], G=winner[1],
                                                              ratio_ball=str(mid_ratio))), indent=2))


if __name__ == '__main__':
    main()
