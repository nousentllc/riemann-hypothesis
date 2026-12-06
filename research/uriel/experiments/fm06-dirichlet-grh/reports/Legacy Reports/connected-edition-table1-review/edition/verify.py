"""Check the delivered bytes and optionally repeat the document build and compact analyses."""
from pathlib import Path
import argparse
import hashlib
import json
import math
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PAPER = ROOT / "manuscript"
EVIDENCE = PAPER / "evidence"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def checksum_files():
    seen = set()
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        expected, relative = line.split("  ", 1)
        path = ROOT / relative
        if Path(relative).is_absolute() or ".." in Path(relative).parts or relative in seen:
            raise ValueError(f"Invalid manifest entry: {relative}")
        if sha(path) != expected:
            raise ValueError(f"Digest differs: {relative}")
        seen.add(relative)
    return len(seen)


def numerical_checks():
    result = {}
    for name, script, record, keys in [
        ("cutoffs_and_fallbacks", EVIDENCE / "review_numbers.py", EVIDENCE / "review-numbers.json",
         ("closest_odd", "fallback", "cutoff_examples")),
        ("iowa_memory", EVIDENCE / "runaway/audit_memory.py", EVIDENCE / "runaway/audit-results.json", ())
    ]:
        actual = json.loads(subprocess.check_output([sys.executable, "-B", script], text=True))
        expected = json.loads(record.read_text())
        for key in keys or expected.keys():
            if actual[key] != expected[key]:
                raise ValueError(f"Different {name} result in {key}. Check host and numerical environment.")
        result[name] = "matches archived numeric fields"
    analysis = EVIDENCE / "cutoff-and-paging"
    with tempfile.TemporaryDirectory() as temp:
        intervals = Path(temp) / "intervals.csv"
        observed = json.loads(subprocess.check_output(
            [sys.executable, "-B", analysis / "check.py", "--intervals", intervals], text=True))
        reference = json.loads((analysis / "results.json").read_text())
        verify_measurements(observed, reference)
        if intervals.read_bytes() != (analysis / "binary64-error-intervals.csv").read_bytes():
            raise ValueError("The regenerated cutoff intervals differ from the archived intervals.")
        checked = json.loads(subprocess.check_output(
            [sys.executable, "-B", analysis / "check_intervals.py", EVIDENCE / "transition-map.csv", intervals],
            text=True))
        if checked != json.loads((analysis / "integer-check.json").read_text()):
            raise ValueError("The integer-arithmetic verification differs from the archived receipt.")
    result["exporter_fidelity"] = json.loads(subprocess.check_output(
        [sys.executable, "-B", EVIDENCE / "exporter-fidelity/reproduce.py"], text=True))
    result["binary64_integer_check"] = checked
    result["paging_window"] = {key: observed["paging"][key] for key in
                               ("samples", "wall_hours", "system_fraction", "read_gib", "written_gib")}
    errata = json.loads(subprocess.check_output([sys.executable, "-B", ROOT / "replay_errata.py"], text=True))
    expected_errata = json.loads((EVIDENCE / "table1-errata/comparison.json").read_text())
    if errata != expected_errata:
        raise ValueError("The subgroup or strict-record comparison differs from the archived result.")
    result["bach_errata"] = errata
    return result


def verify_measurements(actual, expected):
    if type(actual) is not type(expected):
        raise ValueError("Unexpected measurement type.")
    if isinstance(expected, dict):
        if actual.keys() != expected.keys():
            raise ValueError("Measurement fields differ.")
        for key, value in expected.items():
            verify_measurements(actual[key], value)
    elif isinstance(expected, list):
        if len(actual) != len(expected):
            raise ValueError("Measurement series lengths differ.")
        for observed, value in zip(actual, expected):
            verify_measurements(observed, value)
    elif isinstance(expected, float):
        if not math.isclose(actual, expected, rel_tol=1e-12, abs_tol=1e-13):
            raise ValueError(f"Different measured values: {actual}, {expected}")
    elif actual != expected:
        raise ValueError(f"Different recorded values: {actual}, {expected}")


def build_pdf():
    source = next(PAPER.glob("*.tex"))
    pdf = source.with_suffix(".pdf")
    with tempfile.TemporaryDirectory() as temp:
        temp_root = Path(temp)
        fresh = temp_root / "manuscript"
        fresh.mkdir()
        for asset in (source, PAPER / "build.py"):
            shutil.copy2(asset, fresh / asset.name)
        assets = "connected-edition-closed-primality"
        shutil.copytree(ROOT / assets, temp_root / assets)
        subprocess.run([sys.executable, "-B", fresh / "build.py"], check=True, stdout=subprocess.DEVNULL)
        rebuilt = sha(fresh / pdf.name)
        if rebuilt != sha(pdf):
            raise ValueError("PDF bytes differ; compare the compiler, LaTeX packages and font versions.")
        return rebuilt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true")
    parser.add_argument("--numbers", action="store_true")
    parser.add_argument("--lean", type=Path, help="Path to the pinned leanchecker executable")
    parser.add_argument("--con-ron", type=Path, help="Path to the pinned con-ron executable")
    args = parser.parse_args()
    if (args.lean is None) != (args.con_ron is None):
        parser.error("Supply both checker paths to run the omission control.")
    result = {"verified_manifest_entries": checksum_files()}
    if args.numbers:
        result["analyses"] = numerical_checks()
    if args.lean:
        command = [sys.executable, "-B", EVIDENCE / "omission/replay.py", "--lean", args.lean,
                   "--con-ron", args.con_ron]
        result["omission_control"] = json.loads(subprocess.check_output(command, text=True))
    if args.build:
        result["byte_identical_pdf_sha256"] = build_pdf()
        companions = ROOT / "companions"
        with tempfile.TemporaryDirectory() as temp:
            rebuilt = Path(temp) / "note.pdf"
            subprocess.run([sys.executable, "-B", companions / "build_table_note.py", "--output", rebuilt],
                           check=True, stdout=subprocess.DEVNULL)
            digest = sha(rebuilt)
            if digest != sha(companions / "Bach-Huelsbergen-Table-1.pdf"):
                raise ValueError("The rebuilt Table 1 note differs from the archived PDF.")
            result["byte_identical_companion_sha256"] = digest
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
