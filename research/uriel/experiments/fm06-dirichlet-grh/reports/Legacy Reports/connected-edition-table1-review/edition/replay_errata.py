"""Reconcile the printed lists and check both retained rows through direct modular generation."""
import csv
import hashlib
import json
from math import gcd, isqrt
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
BACH = ROOT / "manuscript/evidence/bach-companions"
ERRATA = ROOT / "manuscript/evidence/table1-errata"


def published_pairs(path):
    with path.open(newline="") as stream:
        values = list(csv.reader(stream))
    return [(int(modulus), int(threshold)) for modulus, threshold in values[1:]]


def subgroup_sizes(n, threshold):
    elements = [1]
    present = bytearray(n)
    present[1] = 1
    before = 0
    for prime in range(2, threshold + 1):
        if gcd(prime, n) != 1 or any(prime % d == 0 for d in range(2, isqrt(prime) + 1)):
            continue
        if prime == threshold:
            before = len(elements)
        if present[prime]:
            continue
        old_size = len(elements)
        representative = prime
        while not present[representative]:
            for i in range(old_size):
                unit = representative * elements[i] % n
                if present[unit]:
                    raise ValueError("Cosets overlap before the cycle closes")
                present[unit] = 1
                elements.append(unit)
            representative = representative * prime % n
    phi = sum(gcd(x, n) == 1 for x in range(1, n))
    if not 0 < before < len(elements) == phi:
        raise ValueError(f"Threshold unsupported at {n}")
    return {"before": before, "after": len(elements), "phi": phi}


def main():
    original = published_pairs(BACH / "printed.csv")
    errata = published_pairs(ERRATA / "errata-records.csv")
    with ZipFile(BACH / "bach-inputs.zip") as z:
        data = z.read("bach-notes/data/G_upto_10000000.u8")
    table_hash = hashlib.sha256(data).hexdigest()
    if len(data) != 10000001 or table_hash != "112ba04db001786c759d3ee06f1b0dbd287de02fc896408557d0fba0ac4c2fa7":
        raise ValueError("Unexpected threshold data")
    records = []
    greatest = 0
    for n in range(3, len(data)):
        if data[n] > greatest:
            records.append((n, data[n]))
            greatest = data[n]
    original_in_range = {row for row in original if row[0] < len(data)}
    errata_in_range = {row for row in errata if row[0] < len(data)}
    record_set = set(records)
    if not errata_in_range <= record_set:
        raise ValueError("Unexpected row in errata")
    retained = sorted(record_set - errata_in_range)
    if len(records) != 17 or len(errata_in_range) != 15 or not set(retained) <= original_in_range:
        raise ValueError("Record-list comparison differs")
    rows = []
    for n, threshold in retained:
        earlier = max(data[3:n])
        rows.append({"n": n, "threshold": threshold, "preceding_maximum": earlier, **subgroup_sizes(n, threshold)})
    result = {"range": [3, len(data)-1], "threshold_table_sha256": table_hash,
              "printed_rows_in_range": len(original_in_range), "errata_rows_in_range": len(errata_in_range),
              "strict_records_in_range": len(records), "restored_by_errata": sorted(errata_in_range-original_in_range),
              "printed_nonrecords_in_range": sorted(original_in_range-record_set), "retained_original_rows": rows}
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
