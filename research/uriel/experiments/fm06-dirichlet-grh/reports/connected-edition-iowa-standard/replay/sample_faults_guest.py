"""Read one bounded snapshot of the solo checker's Linux process and cgroup counters."""
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import pwd
import shutil

PROC = Path("/proc")
GROUP = Path("/sys/fs/cgroup/system.slice/fm06-solo.service")
RECEIPTS = Path("/srv/fm06-solo/receipts")
PHASES = ("error", "verdict", "checker-exit", "started", "preflight", "expanding",
          "checking-archive", "waiting-for-archive", "runtime-ready", "preparing")
CHECKERS = {"leanchecker", "lean", "lake", "con-ron", "nanoda_bin"}


def read(path, size=32768):
    try:
        with path.open("rb") as src:
            raw = src.read(size + 1)
        if len(raw) > size:
            raise ValueError(f"Unexpectedly long field: {path.name}")
        return raw.decode().strip()
    except (FileNotFoundError, ProcessLookupError, PermissionError):
        return None


def integers(contents):
    return {key: int(value) for key, value in (line.split() for line in (contents or "").splitlines())}


def counters(path, keys):
    available = integers(read(path))
    return {k: available[k] for k in keys if k in available}


def status(path, keys):
    result = {}
    for line in (read(path) or "").splitlines():
        key, value = line.split(":", 1)
        if key in keys:
            result[key] = int(value.split()[0]) * 1024
    return result


def proc_stat(path):
    raw = read(path)
    if raw is None:
        return None
    lead, _, fields = raw.rpartition(") ")
    values = fields.split()
    # proc_pid_stat(5) field 3 at index zero; /proc/PID/stat aggregates all process threads.
    return {"comm": lead.split(" (", 1)[1], "state": values[0], "minflt": int(values[7]),
            "majflt": int(values[9]), "utime_ticks": int(values[11]), "stime_ticks": int(values[12]),
            "starttime_ticks": int(values[19]), "threads": int(values[17])}


def threads(pid):
    tasks = PROC / str(pid) / "task"
    try:
        ids = sorted(int(entry.name) for entry in tasks.iterdir())
    except (FileNotFoundError, ProcessLookupError, PermissionError):
        return []
    result = []
    for tid in ids[:32]:
        row = proc_stat(tasks / str(tid) / "stat")
        if row:
            result.append({"tid": tid, "thread_leader": tid == pid, **row})
    return result


def input_offsets(process, stream):
    """Kernel file positions identify input reads, including userspace read-ahead."""
    try:
        expected = stream.stat()
        files = list((process / "fd").iterdir())
    except (OSError, ProcessLookupError):
        return []
    offsets = []
    for entry in files:
        try:
            other = entry.stat()
            if (other.st_dev, other.st_ino) != (expected.st_dev, expected.st_ino):
                continue
            fields = (read(process / "fdinfo" / entry.name) or "").splitlines()
            position = next(int(s.split()[1]) for s in fields if s.startswith("pos:"))
            offsets.append({"fd": int(entry.name), "position_bytes": position, "input_bytes": expected.st_size})
        except (OSError, StopIteration):
            continue
    return offsets


def probe():
    if pwd.getpwuid(os.geteuid()).pw_name != "fm06transfer":
        raise PermissionError("Unexpected guest identity")
    active = None
    phase = next((name for name in PHASES if (RECEIPTS/(name + ".json")).is_file()), "awaiting-service")
    start = read(RECEIPTS/"started.json")
    pid = json.loads(start)["pid"] if start else None
    if pid and ("0::/system.slice/fm06-solo.service" in (read(PROC/str(pid)/"cgroup") or "").splitlines()):
        p = PROC / str(pid)
        whole = proc_stat(p / "stat")
        if whole and whole["comm"] == "leanchecker":
            active = {"pid": pid, **whole, "memory_bytes": status(p/"status", ("VmRSS","VmHWM","VmSwap")),
                      "thread_counters": threads(pid),
                      "input_offsets": input_offsets(p, RECEIPTS.parent/"provider.ndjson")}
    candidates = []
    for entry in PROC.iterdir():
        if entry.name.isdecimal():
            name = read(entry / "comm", 256)
            if name in CHECKERS:
                candidates.append({"pid": int(entry.name), "comm": name,
                                   "same_as_recorded_checker": bool(active) and int(entry.name) == pid})
    group = {}
    for name in ("memory.current","memory.peak","memory.high","memory.max","memory.swap.current","memory.swap.peak",
                 "memory.swap.max","memory.pressure","memory.events","memory.events.local","cpu.max",
                 "cpu.stat","cgroup.events"):
        group[name] = read(GROUP/name)
    ancestors = {str(parent): {key: read(parent/key) for key in (
        "memory.high","memory.max","memory.swap.max","memory.current","memory.swap.current",
        "memory.events","memory.events.local","cpu.max","memory.pressure")}
        for parent in (GROUP.parent, GROUP.parent.parent)}
    group["memory.stat"] = counters(GROUP/"memory.stat", ("pgfault","pgmajfault","pgscan","pgsteal","anon",
                                    "file","file_mapped","swapcached","workingset_refault_anon","workingset_refault_file"))
    host = {"memory_bytes": status(PROC/"meminfo", ("MemTotal","MemAvailable","MemFree","SwapTotal","SwapFree","Cached")),
            "vmstat": counters(PROC/"vmstat", ("pgfault","pgmajfault","pswpin","pswpout","oom_kill")),
            "pressure_memory": read(PROC/"pressure/memory"), "cpu_count": os.cpu_count(),
            "visible_cpus": len(os.sched_getaffinity(0)), "disk_total_bytes": shutil.disk_usage("/").total,
            "disk_free_bytes": shutil.disk_usage("/").free, "max_map_count": read(PROC/"sys/vm/max_map_count")}
    return {"schema": 1, "utc": datetime.now(timezone.utc).isoformat(), "phase": phase,
            "boot_id": read(PROC/"sys/kernel/random/boot_id"), "ticks_per_second": os.sysconf("SC_CLK_TCK"),
            "page_bytes": os.sysconf("SC_PAGESIZE"), "kernel": os.uname().release,
            "recorded_checker_pid": pid, "checker": active, "checker_processes": candidates,
            "host": host, "cgroup": group, "cgroup_ancestors": ancestors}


if __name__ == "__main__":
    print(json.dumps(probe(), separators=(",", ":")))
