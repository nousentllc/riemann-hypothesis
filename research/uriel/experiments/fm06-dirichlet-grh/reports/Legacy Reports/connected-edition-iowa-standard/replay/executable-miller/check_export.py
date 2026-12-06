"""Replay the arithmetic model using a pinned toolchain and a prebuilt Miller import."""
import hashlib
import json
import os
import platform
import re
import resource
import shutil
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

WORK = Path(__file__).resolve().parent
MODULE = os.environ.get("FM06_MODULE", "PythonBase")
DEFAULT_PINS = WORK.parent / "FM06_2026-11-30/private_sources"
LEAN_BIN = Path(os.environ.get("FM06_LEAN_BIN", DEFAULT_PINS / "lean-4.36.0-darwin_aarch64/bin")).resolve()
LLS = Path(os.environ.get("FM06_LLS", DEFAULT_PINS / "lls-grh-649ccd812871bba1c41e7a9783ac267d4bdce574"))
TARGETS = {"SquareLoop": ["scan_iff", "strongCore_eq_pinned"],
           "PythonBase": ["scan_iff", "strongCore_eq_pinned", "splitTwo_spec", "coprime_of_strong", "guardedBase_eq_pinned"]}
CLOSURE = ["FM06.SquareLoop.withBound_eq", "FM06.SquareLoop.withBound_iff_prime",
           "FM06.LogInterval.enclosure", "FM06.LogInterval.endpoints_spec",
           "FM06.LogInterval.candidate_sound", "FM06.LogInterval.seriesState_spec",
           "FM06.LogInterval.search_sound", "FM06.LogInterval.exactMode_sound"]
PRECISION = ["FM06.LogInterval."+n for n in ("endpoint_width","coeff_bound","default_width",
    "fixed_schedule_unresolved","exactMode_unresolved","conservativeMode_iff_prime",
    "remainder_tendsto","endpoints_tendsto","eventually_resolves")]
UNLIMITED = ["FM06.LogGap."+name for name in ("floor_lt","eventually_resolves_all","resolves_on_doubling",
    "minimal_precision","unlimitedCutoff_spec","unlimitedMiller_iff_prime")]
if MODULE=="UnlimitedCutoff":
    ROOTS=UNLIMITED
elif MODULE=="AdaptivePrecision":
    ROOTS=PRECISION
elif MODULE=="AdapterClosure":
    ROOTS=CLOSURE
else:
    ROOTS=["FM06.SquareLoop."+n for n in TARGETS[MODULE]]
LIBS = [WORK, LLS / ".lake/build/lib/lean"]
LIBS += [p / ".lake/build/lib/lean" for p in sorted((LLS / ".lake/packages").iterdir())]
ENV = dict(os.environ, PATH=str(LEAN_BIN)+os.pathsep+os.environ["PATH"], LEAN_SYSROOT=str(LEAN_BIN.parent), LEAN_PATH=os.pathsep.join(map(str, LIBS)), LEAN_NUM_THREADS="1")
OUT = WORK / ("receipts-" + MODULE)
PRIVATE = WORK / "private"
STREAM = PRIVATE / (MODULE + ".ndjson")


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def record(name, data):
    (OUT / (name + ".json")).write_text(json.dumps(data, indent=2) + "\n")


def measure(label, cmd, export=False):
    start = time.monotonic()
    date = datetime.now(timezone.utc).isoformat()
    stdout = STREAM if export else OUT / (label + ".stdout")
    def cap_output():
        resource.setrlimit(resource.RLIMIT_FSIZE, (4 * 2**30, 4 * 2**30))
    with stdout.open("wb") as out, (OUT / (label + ".stderr")).open("wb") as err:
        with subprocess.Popen(cmd, cwd=WORK, env=ENV, stdout=out, stderr=err,
                              preexec_fn=cap_output if export else None) as proc:
            _, status, usage = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
    fact = dict(argv=[Path(cmd[0]).name, *[str(a.name if isinstance(a, Path) else a) for a in cmd[1:]]],
        start_utc=date, exit=proc.returncode, wall_seconds=time.monotonic()-start,
        user_seconds=usage.ru_utime, system_seconds=usage.ru_stime,
        peak_rss_bytes=usage.ru_maxrss * (1 if sys.platform=="darwin" else 1024),
        binary_sha256=digest(Path(cmd[0])), stdout_sha256=digest(stdout), stderr_sha256=digest(OUT / (label+".stderr")))
    record(label, fact)
    if proc.returncode:
        raise RuntimeError(f"{label} exited {proc.returncode}")
    return fact


def audit():
    names = {0: ""}
    axioms, roots = set(), {}
    lines = 0
    with STREAM.open("rb") as f:
        for line in f:
            lines += 1
            if line.startswith(b'{"in":'):
                obj=json.loads(line)
                node=obj.get("str") or obj["num"]
                names[obj["in"]]=".".join(filter(None, (names[node["pre"]],node.get("str",str(node.get("i"))))))
            elif line.startswith((b'{"axiom":',b'{"thm":')):
                kind,decl=next(iter(json.loads(line).items()))
                name=names[decl["name"]]
                if kind=="axiom":
                    if decl.get("isUnsafe"):
                        raise ValueError(name)
                    axioms.add(name)
                if name in ROOTS:
                    if kind!="thm" or name in roots or any(type(decl.get(k))!=int for k in ("type","value")):
                        raise ValueError(name)
                    roots[name]={"type_id":decl["type"],"proof_id":decl["value"]}
    if set(roots)!=set(ROOTS) or axioms!={"propext","Classical.choice","Quot.sound"}:
        raise ValueError((roots,axioms))
    proof_hash=digest(STREAM)
    record("stream",dict(bytes=STREAM.stat().st_size,records=lines,sha256=proof_hash,axioms=sorted(axioms),roots=roots))
    return proof_hash


def main():
    OUT.mkdir(exist_ok=True)
    PRIVATE.mkdir(exist_ok=True)
    if not "4.36.0" in subprocess.check_output([LEAN_BIN/"lean","--version"],text=True):
        raise ValueError("Unexpected Lean version")
    if shutil.disk_usage(PRIVATE).free<8*2**30:
        raise ValueError("Insufficient local disk for the bounded export")
    modules=["SquareLoop"] if MODULE=="SquareLoop" else ["SquareLoop","PythonBase"]
    if MODULE in ("AdapterClosure","AdaptivePrecision","UnlimitedCutoff"):
        modules+=["CertifiedCutoff","SuppliedBound","LogInterval","ExactFloor","AdapterClosure"]
    if MODULE in ("AdaptivePrecision","UnlimitedCutoff"):
        modules+=["FinitePrecision","AdaptivePrecision"]
    if MODULE=="AdaptivePrecision":
        modules+=["ReferenceInterface"]
    if MODULE=="UnlimitedCutoff":
        modules+=["LogGap","UnlimitedCutoff","UnlimitedReference"]
    record("platform",dict(system=platform.system(),architecture=platform.machine(),python=platform.python_version(),
        lean=subprocess.check_output([LEAN_BIN/"lean","--version"],text=True).strip(),
        sources={n+".lean":digest(WORK/(n+".lean")) for n in modules}))
    for n in modules:
        measure("elaborate-"+n,[LEAN_BIN/"lean","-j1","-o",n+".olean",n+".lean"])
    measure("export",[LEAN_BIN/"leanexport",MODULE,"--",*ROOTS],True)
    sha=audit()
    checks=[("stock",[LEAN_BIN/"leanchecker","--from-export",STREAM]),
            ("con-ron",[LEAN_BIN/"con-ron","--verified",STREAM])]
    for label,cmd in checks:
        facts=measure(label,cmd)
        raw=(OUT/(label+".stdout")).read_text()+(OUT/(label+".stderr")).read_text()
        hit=re.findall(r"^con-ron: accepted (\d+) declarations \(--verified\)$",raw,re.M)
        ok=len(hit)==1 if label=="con-ron" else raw.splitlines().count("Lean default kernel accepts the solution")==1
        post=digest(STREAM)
        if not ok or post!=sha:
            raise ValueError(f"{label} lacks positive verdict or input identity")
        record(label+"-verdict",dict(accepted=True,exit=facts["exit"],post_sha256=post,
                                     declarations=int(hit[0]) if hit else None))


if __name__=="__main__":
    main()
