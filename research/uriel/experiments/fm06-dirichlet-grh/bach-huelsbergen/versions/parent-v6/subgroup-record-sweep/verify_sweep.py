"""Read every compressed threshold and reconstruct strict records and Table 1 status."""
import argparse
import csv
import gzip
from hashlib import sha256
import json
from pathlib import Path

import numpy as np
from sympy import primerange


def inspect(directory, first, last, table, output):
    files = sorted(directory.glob("*.u16le.gz"), key=lambda path: int(path.name.split("-")[0]))
    printed = {int(row["n"]): int(row["G_printed"])
               for row in csv.DictReader(table.read_text().splitlines())}
    primes = np.zeros(5000, dtype=bool)
    primes[list(primerange(2, len(primes)))] = True
    counts = np.zeros(len(primes), dtype=np.int64)
    cursor = first
    best = 0
    records = []
    rows = {}
    maxima = []
    high_tail = []
    digest = sha256()
    with (output / "blocks.csv").open("w", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(["first", "last", "count", "max_G", "first_argmax", "raw_sha256", "gzip_sha256"])
        for path in files:
            lo, hi = map(int, path.name.split(".")[0].split("-"))
            if lo != cursor or not lo <= hi <= last:
                raise ValueError(f"unexpected coverage at {path}")
            compressed = path.read_bytes()
            data = gzip.decompress(compressed)
            values = np.frombuffer(data, dtype="<u2")
            if len(values) != hi - lo + 1:
                raise ValueError(f"wrong block length at {path}")
            if values.max() >= len(primes) or not primes[values].all():
                raise ValueError(f"nonprime or out of range at {path}")
            moduli = np.arange(lo, hi + 1, dtype=np.int32)
            if np.any(values >= moduli) or np.any(moduli % values == 0):
                raise ValueError(f"nonunit threshold at {path}")
            counts += np.bincount(values, minlength=len(primes))
            digest.update(data)
            peak = int(values.max())
            if peak > best:
                for pos in np.flatnonzero(values > best):
                    value = int(values[pos])
                    if value > best:
                        best = value
                        records.append((lo + int(pos), value))
                maxima.clear()
            if peak == best:
                maxima.extend(lo + int(pos) for pos in np.flatnonzero(values == best))
            if peak >= 101:
                high_tail.extend((lo + int(pos), int(values[pos]))
                                 for pos in np.flatnonzero(values >= 101))
            for n in printed:
                if lo <= n <= hi:
                    rows[n] = int(values[n - lo])
            writer.writerow([lo, hi, len(values), peak, lo + int(values.argmax()),
                             sha256(data).hexdigest(), sha256(compressed).hexdigest()])
            cursor = hi + 1
    if cursor != last + 1 or int(counts.sum()) != last - first + 1:
        raise ValueError(f"incomplete range through {last}, stopped at {cursor - 1}")
    with (output / "records.csv").open("w", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(["n", "G"])
        writer.writerows(records)
    with (output / "printed-status.csv").open("w", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(["n", "G_printed", "G_sweep", "prior_record_n", "prior_max_G", "strict_record"])
        for n, value in rows.items():
            previous = [(k, g) for k, g in records if k < n]
            prior_n, prior_g = previous[-1] if previous else ("", "")
            writer.writerow([n, printed[n], value, prior_n, prior_g, (n, value) in records])
    with (output / "high-tail.csv").open("w", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(["n", "G"])
        writer.writerows(high_tail)
    summary = {
        "first_n": first, "last_n": last, "moduli": last - first + 1, "blocks": len(files),
        "maximum_G": best, "argmax": maxima, "strict_records": len(records),
        "high_tail_G_at_least_101": len(high_tail),
        "raw_u16le_sha256": digest.hexdigest(),
        "histogram": {int(g): int(counts[g]) for g in np.flatnonzero(counts)},
    }
    print(json.dumps(summary, indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--first", type=int, default=3)
    parser.add_argument("--last", type=int, default=999_999_999)
    parser.add_argument("--table", type=Path, default=Path("baseline/printed-table.csv"))
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    inspect(args.directory, args.first, args.last, args.table, args.output)


if __name__ == "__main__":
    main()
