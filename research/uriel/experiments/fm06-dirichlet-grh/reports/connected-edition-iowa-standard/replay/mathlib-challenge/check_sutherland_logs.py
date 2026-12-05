"""Read the two original MIT logs and normalize GNU time's maximum RSS in KiB to GiB."""
import hashlib
import json
import re
import subprocess
from pathlib import Path

ROOT="https://math.mit.edu/~drew/grh/"
def run():
    rows={}
    for label,file in [("default","lean-default-kernel.log"),("tuned","lean-default-kernel-tuned.log")]:
        data=subprocess.check_output(["curl","--disable","--proto","=https","--fail","--silent","--show-error","--max-time","30",ROOT+file])
        text=data.decode()
        def field(pattern):
            matched=re.findall(pattern,text,re.M)
            if len(matched)!=1:raise ValueError(pattern)
            return matched[0]
        elapsed=field(r"Elapsed .*?:\s*(\d+:\d+:\d+)\s*$")
        h,m,s=map(int,elapsed.split(":"))
        rss=int(field(r"Maximum resident set size \(kbytes\):\s*(\d+)"))
        rows[label]=dict(log=ROOT+file,sha256=hashlib.sha256(data).hexdigest(),wall_seconds=h*3600+m*60+s,
            elapsed=elapsed,peak_rss_kib=rss,peak_rss_gib=rss/2**20,
            major_faults=int(field(r"Major \(requiring I/O\) page faults:\s*(\d+)")),
            exit=int(field(r"Exit status:\s*(\d+)")))
    evidence=dict(source=ROOT,scope="Sutherland original five-theorem export, stock Lean 4.36.0, one thread, same binary and export",
        tuned_setting="MIMALLOC_GENERIC_COLLECT=1000000",measurements=rows,
        reported_speed_ratio=rows["default"]["wall_seconds"]/rows["tuned"]["wall_seconds"],
        machine_inventory={"cpu_model":None,"installed_ram":None,"verification_host_os_version":None,"total_cores":None},
        interpretation="Null means not specified by this verification page for the checker machine. Maximum RSS is a process measurement.")
    (Path(__file__).resolve().parent/"sutherland-stock.json").write_text(json.dumps(evidence,indent=2)+"\n")
if __name__=="__main__":run()
