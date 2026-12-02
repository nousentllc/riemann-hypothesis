"""Compute conservative CPU and footprint bounds from Darwin's observed per-process counters."""
from datetime import datetime
from hashlib import file_digest
import json
from pathlib import Path


def summary(directory, evidence):
    series = directory / "usage.jsonl"
    with series.open() as lines:
        header = json.loads(next(lines))
        samples = list(map(json.loads, lines))
    numer, denom = header["timebase_numer"], header["timebase_denom"]
    assert min(numer, denom, header["poll_seconds"]) > 0
    admitted={s["tool"] for s in samples}
    assert admitted and admitted <= {"con-ron","leanchecker"}
    result = {}
    for label, tool in [("conron","con-ron"),("leanchecker","leanchecker")]:
        if tool not in admitted:
            continue
        runs = [s for s in samples if s["tool"] == tool]
        terminal = json.loads((evidence / (label + ".json")).read_text())
        start = datetime.fromisoformat(terminal["started_utc"]).timestamp()
        end = start + terminal["wall_seconds"]
        assert terminal["exit"] == 0 and terminal["command"][0] == tool
        assert all(start-1 <= row["epoch"] <= end+2 for row in runs)
        assert all(b["epoch"] >= a["epoch"] for a,b in zip(runs,runs[1:]))
        # Each observation of an accumulated counter is a lower bound on its final value.
        ticks = max(r["user_ticks"]+r["system_ticks"] for r in runs)
        peak = max(r["peak_footprint_bytes"] for r in runs)
        assert peak >= max(r["footprint_bytes"] for r in runs)
        result[tool] = dict(samples=len(runs), first_observation_epoch=runs[0]["epoch"],
                            last_observation_epoch=runs[-1]["epoch"],
                            observed_cpu_milliseconds_lower_bound=ticks*numer//(denom*10**6),
                            observed_peak_footprint_bytes_lower_bound=peak,
                            wall_seconds=terminal["wall_seconds"],
                            last_sample_to_terminal_approx_seconds=round(end-runs[-1]["epoch"],3))
    with series.open("rb") as f:
        checksum = file_digest(f,"sha256").hexdigest()
    return dict(**header, sample_series_sha256=checksum, checkers=result,
                scope="Core time sums process user and system time across threads. "
                      "The last pre-exit samples bound the final CPU time and lifetime memory high-water mark from below.")


if __name__ == "__main__":
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path)
    p.add_argument("terminal_evidence",type=Path)
    args=p.parse_args()
    print(json.dumps(summary(args.directory,args.terminal_evidence),indent=2))
