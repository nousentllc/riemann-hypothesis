"""Assemble the checked proofs and verify every archived byte against the manifest."""
import hashlib
import json
from pathlib import Path
import re
import zipfile

BASE = Path(__file__).resolve().parent


def digest(path):
    with path.open("rb") as src:
        return hashlib.file_digest(src, "sha256").hexdigest()


def read_receipt(label):
    data = json.loads((BASE / f"{label}.json").read_text())
    assert data["exit"] == 0, label
    return data


def read_block(a):
    obs = (BASE / f"observe{a}.log").read_text()
    b = int(re.search(r"^range \d+ (\d+)$", obs, re.M)[1])
    x = int(re.search(r"^x (\d+)$", obs, re.M)[1])
    bn = int(re.search(r"^bn (\d+)$", obs, re.M)[1])
    sums = {int(q): int(s) for q, s in re.findall(r"^sum (\d+) (\d+)$", obs, re.M)}
    assert list(sums) == list(range(a, b)) and all(s < bn for s in sums.values())
    recorded = (BASE / f"interval{a}.log").read_text()
    expected = "[propext, Classical.choice, Quot.sound]"
    names = ["block_ok","factor_cost","interval_sound"]
    for name in names:
        assert f"'W03Analytic.Block{a}.{name}' depends on axioms: {expected}" in recorded
    labels = ["observe","candidate","interval","export","independent","leanchecker"]
    receipts = {k:read_receipt(f"{k}{a}") for k in labels}
    independent = (BASE / f"independent{a}.log").read_text()
    ndecl = int(re.search(r"accepted (\d+) declarations \(--verified\)", independent)[1])
    assert "Lean default kernel accepts the solution" in (BASE / f"leanchecker{a}.log").read_text()
    export = BASE / f"export{a}.log"
    return dict(start=a,end_exclusive=b,cutoff=x,costs=sums,budget=bn,axioms=expected,
                declarations=ndecl,export_bytes=export.stat().st_size,export_sha256=digest(export),
                block_source_bytes=(BASE/f"Block{a}.lean").stat().st_size,receipts=receipts)


def main():
    blocks = [read_block(a) for a in [287, 2048]]
    (BASE / "results.json").write_text(json.dumps({"date":"2026-11-30","api_requests":0,
        "incremental_paid_compute_usd":0,"baseline_native_axioms_removed":0,"blocks":blocks},indent=2)+"\n")
    report_file = BASE/"REPORT.md"
    report = report_file.read_text().split("\n## Measured verification results\n")[0].rstrip()
    report += "\n\n## Measured verification results\n\nBoth proof exports passed verified con-ron and Lean’s export checker. The Boolean, divisor costs and interval statements each printed exactly `propext`, `Classical.choice`, and `Quot.sound`.\n\n"
    report += "| Block | Block proof, wall s | Interval bridge, wall s | Export bytes | Declarations | con-ron, wall s | Lean checker, wall s |\n|---|---:|---:|---:|---:|---:|---:|\n"
    for d in blocks:
        r=d["receipts"]
        report += f'| [{d["start"]},{d["end_exclusive"]}) | {r["candidate"]["wall_seconds"]:.2f} | {r["interval"]["wall_seconds"]:.2f} | {d["export_bytes"]:,} | {d["declarations"]:,} | {r["independent"]["wall_seconds"]:.2f} | {r["leanchecker"]["wall_seconds"]:.2f} |\n'
    report_file.write_text(report)
    names = ["REPORT.md","results.json","BoundedTable.lean","DirectTrial.lean","Observe.lean",
             "Observe2048.lean","check.py","make_block.py","schedule.py","schedule.json","replay.sh",
             "toolchain.json","pinned-source-hashes.json","dependency-pins.json","assemble.py","operations-receipt.json"]
    for stem in ["direct287","bounded_final"]:
        names.extend([stem+".json",stem+".log"])
    for d in blocks:
        a=d["start"]
        names.extend([f"Block{a}.lean",f"Interval{a}.lean"])
        for stem in d["receipts"]:
            names.extend([f"{stem}{a}.log",f"{stem}{a}.json"])
    checksums={name:digest(BASE/name) for name in sorted(names)}
    (BASE/"SHA256SUMS").write_text("".join(f"{h}  {name}\n" for name,h in checksums.items()))
    dest=BASE.parent/(BASE.name+".zip")
    with zipfile.ZipFile(dest,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=5) as z:
        for name in [*checksums,"SHA256SUMS"]:
            z.write(BASE/name,BASE.name+"/"+name)
    with zipfile.ZipFile(dest) as z:
        assert z.read(BASE.name+"/SHA256SUMS")==(BASE/"SHA256SUMS").read_bytes()
        for name,h in checksums.items():
            with z.open(BASE.name+"/"+name) as f:
                assert hashlib.file_digest(f,"sha256").hexdigest()==h, name
    print(json.dumps({"zip":dest.name,"bytes":dest.stat().st_size,"entries":len(checksums)+1,"sha256":digest(dest)}))


if __name__=="__main__":
    main()
