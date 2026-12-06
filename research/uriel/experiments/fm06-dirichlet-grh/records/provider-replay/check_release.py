"""Check anonymously fetched public artifacts against the exact committed bytes."""
from urllib.parse import quote
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import re
import subprocess
from pathlib import Path
from provider_restore import write

def check(repo,ref,out,checkpoint=False):
    if not re.fullmatch("[a-f0-9]{40}",ref):raise ValueError("Expected full Git revision")
    track="research/uriel/experiments/fm06-dirichlet-grh/"
    slug="reports/FM06-From-Finite-Certification-to-the-Dirichlet-Provider"
    legacy_slug=slug.replace("reports/", "reports/Legacy Reports/", 1)
    if subprocess.run(["git", "-C", str(repo), "cat-file", "-e", ref+":"+track+legacy_slug+".pdf"],
                      stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0:
        slug=legacy_slug
    names=[slug+s for s in (".zip",".pdf",".tex")]+["README.md","reports/README.md","records/provider-replay/README.md",
      "records/provider-replay/evidence/source-build-two.json","records/provider-replay/evidence/coverage-control/result.json"]
    pair="fresh-checkers" if checkpoint else "checkers"
    names.extend("records/provider-replay/evidence/"+pair+"/"+file for file in ("result.json","leanchecker.log","conron.log"))
    if not checkpoint:names.append("records/provider-replay/result.json")
    def receive(name):
        path=track+name
        url="https://raw.githubusercontent.com/nousentllc/riemann-hypothesis/"+ref+"/"+quote(path)
        data=subprocess.check_output(["curl","--proto","=https","--proto-redir","=https","--fail","--location","--silent",
          "--show-error","--retry","2","--max-time","90",url])
        committed=subprocess.check_output(["git","-C",str(repo),"show",ref+":"+path])
        assert data==committed,name
        return name,dict(bytes=len(data),sha256=hashlib.sha256(data).hexdigest())
    with ThreadPoolExecutor(max_workers=3) as pool:files=dict(pool.map(receive,names))
    write(out,dict(commit=ref,files=files))
    print("Verified",len(files),"anonymous public downloads")
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo",type=Path,required=True);p.add_argument("--ref",required=True);p.add_argument("--out",type=Path,required=True)
    p.add_argument("--checkpoint",action="store_true")
    a=p.parse_args();check(a.repo,a.ref,a.out,a.checkpoint)
