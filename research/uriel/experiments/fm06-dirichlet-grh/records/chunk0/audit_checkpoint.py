"""Recompute the chunk 0 closure census and reconcile archived receipts."""

import csv
from hashlib import sha256
import json
from pathlib import Path
import re

from replay_consumers import NATIVE, axiom_delta

RECORD = Path(__file__).resolve().parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
START, PREVIOUS_END, FULL_END = 3, 126539, 2**17
# Endpoint, archived paired export, certificate input directories.
PREFIX = (
    (1024, "compact-low", ()),
    (2048, "segment", ("certificates",)),
    (4098, "next-slice", ("next-slice",)),
    (8195, "third-slice", ("third-slice",)),
    (10245, "fourth-slice", ("fourth-slice",)),
    (16389, "fifth-slice", ("fifth-slice",)),
    (24580, "sixth-slice", ("sixth-slice",)),
    (32803, "seventh-slice", ("seventh-slice", "frontier-32803-link")),
    (49169, "eighth-slice", ("eighth-slice",)),
    (65595, "ninth-slice", ("ninth-slice",)),
    (98385, "tenth-slice", ("tenth-slice",)),
    (PREVIOUS_END, "eleventh-slice", ("eleventh-slice", "dense")),
    (FULL_END, "twelfth-slice", ("twelfth-slice",)),
)
FORMER_DISJOINT = (123861, 126539)


def read_json(path):
    return json.loads(path.read_text())


def read_csv(path):
    with path.open(newline="") as source:
        return list(csv.DictReader(source))


def require(test, message):
    if not test:
        raise ValueError(message)


def verify_export(folder, row):
    log_dir = RECORD / "evidence" / folder
    export = read_json(log_dir / "export_segment.json")
    audit = read_json(log_dir / "stream-audit.json")
    require(export["exit"] == 0, f"{folder}: export exit status")
    require(export["stream_sha256"] == audit["sha256"] == row["sha256"],
            f"{folder}: stream digest")
    require(export["stream_bytes"] == audit["bytes"] == int(row["bytes"]),
            f"{folder}: stream size")
    require(set(audit["axiom_declarations"]) == AXIOMS, f"{folder}: serialized axioms")
    require(set(audit["roots"]) == set(export["command"][3:]), f"{folder}: selected proof roots")
    require(all(r["type_id"] > 0 and r["proof_id"] > 0 for r in audit["roots"].values()),
            f"{folder}: proof and type identifiers")
    for program, argument in (("leanchecker", "--from-export"), ("conron", "--verified")):
        label = f"{program}_segment"
        receipt = read_json(log_dir / f"{label}.json")
        log = (log_dir / f"{label}.log").read_bytes()
        require(receipt["exit"] == int(row[f"{program}_exit"]) == 0
                and row[program] == "accepted", f"{folder}: {program} exit status")
        require(argument in receipt["command"] and sha256(log).hexdigest() == receipt["log_sha256"],
                f"{folder}: {program} command and log digest")
        require(receipt["wall_seconds"] == float(row[f"{program}_wall_s"]),
                f"{folder}: {program} wall time")
        if program == "conron":
            accepted = re.findall(rb"^con-ron: accepted (\d+) declarations \(--verified\)$", log, re.M)
            require(accepted == [row["conron_declarations"].encode()], f"{folder}: accepted declarations")
        else:
            require(b"kernel accepts" in log, f"{folder}: default kernel verdict")
    return {
        "evidence": folder,
        "export_role": row["role"],
        "roots": len(audit["roots"]),
        "export_bytes": audit["bytes"],
        "export_sha256": audit["sha256"],
        "leanchecker_wall_s": float(row["leanchecker_wall_s"]),
        "conron_wall_s": float(row["conron_wall_s"]),
        "conron_declarations": int(row["conron_declarations"]),
    }


def verify_conditional(row):
    directory = RECORD / "evidence/conditional-closure"
    export = read_json(directory / "export_conditional.json")
    audit = read_json(directory / "stream-audit.json")
    require(export["exit"] == 0 and export["stream_sha256"] == audit["sha256"] == row["sha256"],
            "conditional export digest")
    require(export["stream_bytes"] == audit["bytes"] == int(row["bytes"]),
            "conditional export size")
    require(set(audit["axiom_declarations"]) == AXIOMS | NATIVE, "conditional serialized axioms")
    require(set(audit["roots"]) == set(export["command"][3:]), "conditional roots")
    require(all(p["type_id"] > 0 and p["proof_id"] > 0 for p in audit["roots"].values()),
            "conditional proof identifiers")
    build_log = (directory / "Chunk0Consumers.log").read_text()
    delta = axiom_delta(build_log)
    require(delta == read_json(directory / "axiom-delta.json"), "same-session conditional axiom delta")
    for program, status, marker in (
        ("leanchecker", 0, b"Lean default kernel accepts the solution"),
        ("conron", 2, b"declined: non-standard axiom [at axiom LLS.chunk2_ok_1."),
    ):
        label = f"{program}_conditional"
        log = (directory / f"{label}.log").read_bytes()
        receipt = read_json(directory / f"{label}.json")
        require(receipt["exit"] == int(row[f"{program}_exit"]) == status and marker in log,
                f"conditional {program} verdict")
        require(sha256(log).hexdigest() == receipt["log_sha256"], f"conditional {program} log digest")
        require(receipt["wall_seconds"] == float(row[f"{program}_wall_s"]),
                f"conditional {program} wall time")
    return dict(export_sha256=audit["sha256"], export_bytes=audit["bytes"],
                serialized_axioms=audit["axiom_declarations"], axiom_delta=delta)


def census():
    schedule = [(int(r["a"]), int(r["b"]), int(r["x"]))
                for r in read_csv(RECORD / "claude/survey/blocks.csv")]
    starts = [START, *(b for _, b, _ in schedule)]
    for start, (a, b, _) in zip(starts, schedule):
        require(start == a and b == min(FULL_END, a + max(1, a >> 10)), f"schedule at {a}")
    require(starts[-1] == FULL_END, "terminal schedule endpoint")
    boundary = {start: i for i, start in enumerate(starts)}
    pointwise = {int(r["q"]) for r in read_csv(RECORD / "claude/survey/fallbacks_ge1024.csv")}
    index = {r["target"]: r for r in read_csv(RECORD.parents[1] / "reproduction/export-matrix.csv")}

    def tranche(lo, hi, evidence, directories):
        original = schedule[boundary[lo]:boundary[hi]]
        observed = verify_export(evidence, index[
            "chunk0-to-1024-compact" if lo == START else f"chunk0-{lo}-{hi}"
        ])
        row = {"lo": lo, "hi": hi, "blocks": len(original), **observed}
        if directories:
            families = [f for d in directories for f in read_json(RECORD / d / "budgets.json")]
            generated = [(r["a"], r["b"], r["x"]) for f in families for r in f["rows"]]
            require(generated == original, f"{evidence}: generated schedule and cutoffs")
            point = {q for q in pointwise if lo <= q < hi}
            shared = {r["q"] for f in families for r in f["hits"]}
            require(point <= shared and all(lo <= q < hi for q in shared),
                    f"{evidence}: exception set")
            row.update(pointwise_cases=len(point), shared_cases=len(shared),
                       shared_only_cases=len(shared - point))
        return row

    low = START
    packed = []
    for high, evidence, directories in PREFIX:
        row = tranche(low, high, evidence, directories)
        row["prefix_blocks"] = boundary[high]
        packed.append(row)
        low = high
    prior_dense = tranche(*FORMER_DISJOINT, "dense", ("dense",))
    require(packed[-2]["lo"] < prior_dense["lo"] < prior_dense["hi"] == PREVIOUS_END,
            "dense proof counted in the contiguous prefix")
    require(packed[-1]["lo"] == PREVIOUS_END and packed[-1]["blocks"] == 37,
            "exact final tranche")
    proof_dir = RECORD / "evidence/twelfth-slice"
    roots = read_json(proof_dir / "stream-audit.json")["roots"]
    composition = (proof_dir / "Chunk0Closure.log").read_text()
    require("checkChunk 1024 10 3 (2 ^ 17) = true" in composition
            and "3 ≤ q → q < 2 ^ 17 → LLS.Good2 q" in composition, "exact closure theorem types")
    for theorem in ("chunk0_checked", "good2_below131072"):
        name = f"FM06.Chunk0.{theorem}"
        require(name in roots and f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                in composition, f"closure theorem {name}")
    require(boundary[FULL_END] == len(schedule) == 6579, "all original transitions")
    return {
        "full_chunk_blocks": len(schedule),
        "prefix_blocks": boundary[FULL_END],
        "prefix_endpoint_exclusive": FULL_END,
        "terminal_fuel": FULL_END - START - boundary[FULL_END],
        "open_blocks": 0,
        "verified_unique_blocks": boundary[FULL_END],
        "pointwise_cases_1024_to_prefix": sum(r.get("pointwise_cases", 0) for r in packed),
        "shared_cases_1024_to_prefix": sum(r.get("shared_cases", 0) for r in packed),
        "prefix_tranches": packed,
        "conditional_consumer_export": verify_conditional(index["conditional0"]),
        "former_disjoint_tranche": prior_dense,
    }


if __name__ == "__main__":
    print(json.dumps(census(), indent=2))
