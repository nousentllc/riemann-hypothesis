"""Compare the archival tables with verified thresholds and the global records."""
import csv
import json
from pathlib import Path


def read_rows(path, value_key):
    with path.open(newline="") as source:
        return {int(row["n"]): int(row[value_key]) for row in csv.DictReader(source)}


def main():
    base = Path(__file__).resolve().parent
    tables = base / "baseline"
    results = Path.cwd()
    records = read_rows(results / "records.csv", "G")
    observations = json.loads((results / "point-checks.json").read_text())["samples"]
    checks = {row["n"]: row for row in observations}
    reports = {}
    for label, name, key in [
        ("original", "printed-table.csv", "G_printed"),
        ("errata", "errata-table.csv", "G"),
    ]:
        rows = read_rows(tables / name, key)
        for n, g in rows.items():
            point = checks[n]
            if point["G"] != g or point["index_before"] <= 1 or point["index_at"] != 1:
                raise ValueError(f"printed row fails at modulus {n}")
        reports[label] = {
            "rows_checked": len(rows),
            "strict_record_rows": len(rows.keys() & records.keys()),
            "nonrecord_rows": [[n, g] for n, g in rows.items() if n not in records],
            "omitted_records": [[n, g] for n, g in records.items() if n not in rows],
        }
    print(json.dumps(reports, indent=2))


if __name__ == "__main__":
    main()
