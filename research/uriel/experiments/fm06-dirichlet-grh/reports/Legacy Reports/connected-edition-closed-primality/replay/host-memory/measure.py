"""Extract only the public memory counters from the Iowa receipts and summarize the local ABBA contrast."""
import argparse
from datetime import datetime,timezone
import hashlib
import json
from pathlib import Path
import re
import statistics

def sha(path):
    with path.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
def field(s,k):
    return int(re.search(r"^"+k+r":\s+(\d+)(?: kB)?$",s,re.M)[1])
def main(a):
    history=[]
    for label in ("armed","before","stop"):
        f=a.handoff/(label+".json");r=json.loads(f.read_text())
        history.append(dict(sample=label,source_sha256=sha(f),utc=datetime.fromtimestamp(r["unix"],timezone.utc).isoformat(),
            process={k:field(r["status"],k) for k in ("VmRSS","VmHWM","VmSwap","RssAnon","THP_enabled","HugetlbPages")},
            machine={k:field(r["meminfo"],k) for k in ("AnonHugePages","MemAvailable","Hugepagesize","ShmemHugePages","FileHugePages")}))
    text=a.console.read_text().replace("\r","")
    pattern=r"RUN (\d+) (always|never) [^\n]*\n(.*?)END_RUN \1\n"
    runs=[]
    for number,mode,body in re.findall(pattern,text,re.S):
        usage=re.search(r"^USAGE ([.\d]+) ([.\d]+) ([.\d]+) (\d+) (\d+) (\d+) (\d+)$",body,re.M)
        if not usage or int(usage[7]) or "Lean default kernel accepts the solution" not in body:raise ValueError("Incomplete verdict")
        huge=[int(x) for x in re.findall(r"AnonHugePages:=(\d+)",body)]
        runs.append(dict(run=int(number),policy=mode,wall_seconds=float(usage[1]),user_seconds=float(usage[2]),
            sys_seconds=float(usage[3]),peak_rss_kib=int(usage[4]),major_faults=int(usage[5]),minor_faults=int(usage[6]),
            peak_sampled_anon_huge_kib=max(huge),samples=len(huge),accepted=True))
    if [r["policy"] for r in runs]!=["always","never","never","always"] or "END_FM06 SUCCESS" not in text:raise ValueError("Incomplete protocol")
    hashes=re.findall(r"(?:WARM|AFTER) ([0-9a-f]{64})",text)
    if hashes!=["4683e113851e1c800dc7b0d563e7a3eff3acba7dc58e2c5d951cc35048c79260"]*2:raise ValueError("Input identity mismatch")
    grouped={m:statistics.mean(r["peak_rss_kib"] for r in runs if r["policy"]==m) for m in ("always","never")}
    result=dict(prior_iowa_samples=history,prior_units="kibibytes except THP_enabled",iowa_global_enabled_policy=None,
            iowa_checker_smaps_anon_huge_kib=None,guest_kernel=text.splitlines()[0],guest_input_sha256=hashes[0],
            guest_verdicts=runs,guest_peak_rss_mean_kib=grouped,guest_always_over_never_rss_ratio=grouped["always"]/grouped["never"],
            console_sha256=sha(a.console),scope="AArch64 Grothendieck–Messing control. Full-stream performance and the Iowa host policy are unresolved.")
    a.output.write_text(json.dumps(result,indent=2,ensure_ascii=False)+"\n")
if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ("handoff","console","output"):parser.add_argument("--"+key,type=Path,required=True)
    main(parser.parse_args())
