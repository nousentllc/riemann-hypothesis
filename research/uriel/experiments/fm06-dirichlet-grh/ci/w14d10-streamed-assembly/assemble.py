#!/usr/bin/env python3
"""Generate an exact interval join from the verified original batch receipt."""
import json
import pathlib
import re
import sys

RUN = 48485480115
PIN = "9df5699ca30b30774eaa2a22379af533887532ec"
B = 10000000


def require(condition, message):
    if not condition:
        raise ValueError(message)


def selected(receipt, limit):
    require(type(limit) is int and limit in (5, 10, 20, 100), "invalid scope")
    require(receipt.get("status") == "PASS" and receipt.get("run") == RUN
            and receipt.get("pin") == PIN, "recovery provenance")
    records = receipt["batches"]
    require(len(records) in (20, 100) and len(records) >= limit, "recovery extent")
    require(receipt["module_count"] == 21 * len(records), "compiled module count")
    require(receipt["import_bytes"] == sum(r["import_bytes"] for r in records), "import byte count")
    for i, r in enumerate(records):
        tag = f"B10000000Y167Batch{i:03d}"
        require(r["batch"] == i and r["lo"] == 3 + (B - 2) * i // 100
                and r["hi"] == 2 + (B - 2) * (i + 1) // 100, "batch interval")
        require(r["module"] == "OddScale" + tag
                and r["root"] == f"FM06.OddScale.{tag}.excluded", "batch declaration identity")
        require(type(r["run_attempt"]) is int and r["run_attempt"] >= 1
                and r["job_id"] > 0 and r["artifact_id"] > 0
                and r["artifact_name"] == f"fm06-w14-odd-packed-10m-batch-{i}-{RUN}-{r['run_attempt']}"
                and r["zip_bytes"] > 0 and r["import_bytes"] > 0, "batch custody identity")
        for field in ("source_sha256", "olean_sha256", "artifact_sha256"):
            require(re.fullmatch(r"[0-9a-f]{64}", r[field]) is not None, field)
    for key in ("module", "root", "job_id", "artifact_id"):
        require(len({r[key] for r in records}) == len(records), "duplicate " + key)
    return records[:limit]


def cover(records):
    if len(records) == 1:
        return "exact " + records[0]["root"] + " (by omega) (by omega) χ hl hl3 ho hp"
    middle = len(records) // 2
    return (f"by_cases hcut : f < {records[middle]['lo']}\n· "
            + cover(records[:middle]).replace("\n", "\n  ") + "\n· "
            + cover(records[middle:]).replace("\n", "\n  "))


def render(records, limit):
    hi = records[-1]["hi"]
    tag = "B10000000Y167" if limit == 100 else f"B10000000Y167Prefix{limit:03d}"
    module = "OddScaleAll10M" if limit == 100 else "OddScale" + tag
    root = f"FM06.OddScale.{tag}.completeOdd"
    lines = ["import " + r["module"] for r in records]
    lines += [f"namespace FM06.OddScale.{tag}",
              "open FM06.Obstruction FM06.OddExecution",
              "set_option maxHeartbeats 0", "set_option maxRecDepth 100000"]
    lines.append(f"theorem completeOdd {{f l : ℕ}} [NeZero f] (hf : f ≤ {hi}) "
                 "(χ : DirichletCharacter ℂ f) (hl : l.Prime) (hl3 : 3 ≤ l) "
                 "(ho : orderOf χ = l) (hp : χ.IsPrimitive) : "
                 "10000000 < obstructionCost f 167 χ := by\n"
                 "  have hf3 := (conductorCandidate χ hl hl3 ho hp).1\n  "
                 + cover(records).replace("\n", "\n  "))
    lines += ["#print axioms completeOdd", f"end FM06.OddScale.{tag}"]
    plan = {"B": B, "conductor_hi": hi, "cutoff": 167, "batches": limit,
            "module": module, "root": root, "records": records}
    return "\n\n".join(lines) + "\n", plan


def probe_text(records):
    return "\n".join(["import " + r["module"] for r in records]
                     + ["#check " + r["root"] for r in records]) + "\n"


def generate(out, limit):
    receipt = json.loads((out / "recovery-receipt.json").read_text())
    records = selected(receipt, limit)
    source, plan = render(records, limit)
    module = plan["module"]
    (out / (module + ".lean")).write_text(source)
    (out / (module + "-plan.json")).write_text(json.dumps(plan, indent=2) + "\n")
    if limit == 100:
        (out / "OddScaleImports100.lean").write_text(probe_text(records))
    return module


if __name__ == "__main__":
    print(generate(pathlib.Path(sys.argv[1]), int(sys.argv[2])))
