"""Summarize the observed interval of the independent solo checker samples from local records."""
from datetime import datetime
import json
from pathlib import Path
import sys


def summarize(records):
    bodies = [row for row in records if row.get("boot_id")]
    timeline = [r for r in bodies if r.get("checker")]
    errors = sum(r.get("phase") == "sample-unavailable" for r in records)
    result = {"observations": len(bodies), "sampling_errors": errors,
              "observed_phases": list(dict.fromkeys(r["phase"] for r in bodies)),
              "kernel_observations": len(timeline), "start_utc": bodies[0]["utc"] if bodies else None,
              "end_utc": bodies[-1]["utc"] if bodies else None,
              "terminal_event": records[-1]["phase"] if records else None}
    if not timeline:
        return result
    first, last = timeline[0], timeline[-1]
    identity = {(r["boot_id"], r["checker"]["pid"], r["checker"]["starttime_ticks"],
                 r["ticks_per_second"]) for r in timeline}
    if len(identity) != 1:
        raise ValueError("Cannot aggregate distinct process, boot or clock identities")
    def utc(row):
        return datetime.fromisoformat(row["utc"]).timestamp()
    elapsed = utc(last)-utc(first)
    def delta(key):
        return last["checker"][key]-first["checker"][key]
    system = delta("stime_ticks") / first["ticks_per_second"]
    user = delta("utime_ticks") / first["ticks_per_second"]
    competing = [r for r in timeline if any(not check["same_as_recorded_checker"] for check in r["checker_processes"])]
    result["checker_interval"] = {
        "pid": first["checker"]["pid"], "starttime_ticks": first["checker"]["starttime_ticks"],
        "first_utc": first["utc"], "last_utc": last["utc"], "elapsed_seconds": round(elapsed,3),
        "observed_user_seconds": user, "observed_system_seconds": system,
        "cpu_core_equivalents": round((user+system)/elapsed,5) if elapsed else None,
        "initial_process_majflt": first["checker"]["majflt"], "final_process_majflt": last["checker"]["majflt"],
        "observed_majflt_delta": delta("majflt"), "observed_minflt_delta": delta("minflt"),
        "max_observed_VmHWM_bytes": max(r["checker"]["memory_bytes"].get("VmHWM",0) for r in timeline),
        "max_observed_VmSwap_bytes": max(r["checker"]["memory_bytes"].get("VmSwap",0) for r in timeline),
        "min_host_MemAvailable_bytes": min(r["host"]["memory_bytes"]["MemAvailable"] for r in timeline),
        "observations_with_competing_checkers": len(competing), "max_gap_seconds": round(max(
            (utc(b)-utc(a) for a,b in zip(timeline,timeline[1:])), default=0),3),
        "task_names_seen": sorted({task["comm"] for r in timeline for task in r["checker"]["thread_counters"]})}
    return result


if __name__=="__main__":
    filename = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent/"guest-evidence/fault-samples.ndjson"
    with filename.open() as handle:
        print(json.dumps(summarize([json.loads(line) for line in handle]),indent=2))
