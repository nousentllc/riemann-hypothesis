"""Rehash both actual exports and the pinned checker binaries after their terminal verdicts."""
import argparse
from pathlib import Path
import subprocess
from provider_restore import load, sha, write

def verify(work, bins, toolchain_file):
    tools=load(toolchain_file)
    versions={n:sha(bins/n) for n in tools["sha256"]}
    assert versions==tools["sha256"]
    assert subprocess.check_output([bins/"lean","--version"],text=True).strip()==tools["lean_version"]
    checks={}
    for family in ("500","fresh-two"):
        d=work/"runs"/family
        r=load(d/"evidence/result.json")
        x=load(d/"evidence/export.json")
        h=sha(d/"branches.ndjson");length=(d/"branches.ndjson").stat().st_size
        assert r["stream"]["sha256"]==x["stream_sha256"]==h
        assert r["stream"]["bytes"]==x["stream_bytes"]==length
        assert r["harness_sha256"]==sha(d/"BranchReadback.lean")
        assert r["harness_olean_sha256"]==sha(d/"BranchReadback.olean")
        assert all(r[k]["exit"]==0 for k in ("leanchecker","conron"))
        checks[family]=dict(stream_sha256=h,stream_bytes=length,harness_sha256=r["harness_sha256"],
          leanchecker_log_sha256=sha(d/"evidence/leanchecker.log"),conron_log_sha256=sha(d/"evidence/conron.log"))
    write(work/"postcheck-streams.json",dict(version=tools["lean_version"],binaries=versions,checks=checks))
    print("Rehashed both completed exports, imported harnesses and all four pinned executables")
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for n in ("work","bin","toolchain"):p.add_argument("--"+n,type=Path,required=True)
    a=p.parse_args();verify(a.work,a.bin,a.toolchain)
