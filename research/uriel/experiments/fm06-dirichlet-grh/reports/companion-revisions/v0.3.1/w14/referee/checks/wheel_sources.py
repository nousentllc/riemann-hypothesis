"""Read pinned public sources, verify Git blob identities, and audit cutoff selection.
Uses standard HTTPS plus SymPy, runs bounded checks and inspects the historical
W04 survivor list; the large search is never executed.
"""
import base64
import csv
import hashlib
import io
import json
import re
from concurrent.futures import ThreadPoolExecutor
from urllib.request import urlopen
from sympy import Matrix, diag, factorint, kronecker_symbol, primerange
from sympy.matrices.normalforms import hermite_normal_form
from referee import local_cyclic_coordinates

API="https://api.github.com/repos/nousentllc/riemann-hypothesis"
PREFIX="research/uriel/experiments/fm06-dirichlet-grh/"
HIST="107a1194d4f48458a66340935fb889d03b13ab09"
ACCEPT="c5ae4447953ae134066a84fc8ae36ff696061cf8"
sources={
  "w03_cpp":(HIST,"bach-huelsbergen/versions/w03-w05/code/quadratic_conductor.cpp"),
  "w04_cpp":(HIST,"bach-huelsbergen/versions/w04-w06/code/quadratic_conductor.cpp"),
  "w03_driver":(HIST,"bach-huelsbergen/versions/w03-w05/reproduce.sh"),
  "w04_driver":(HIST,"bach-huelsbergen/versions/w04-w06/reproduce.sh"),
  "w04_log":(HIST,"bach-huelsbergen/versions/w04-w06/receipts/quadratic-1e11-y139.log"),
  "w04_survivors":(HIST,"bach-huelsbergen/versions/w04-w06/receipts/quadratic-1e11-y139-candidates.csv"),
  "pilot":(ACCEPT,"ci/w14-wheel/wheel-and-bands.mjs"),
  "generator":(ACCEPT,"ci/w14-quadratic-execution/generate.py"),
  "wheel":(ACCEPT,"ci/w14-wheel-lean/WheelArithmetic.lean"),
  "consumer":(ACCEPT,"ci/w14-quadratic-integration/QuadraticIntegration.lean"),
  "final":(ACCEPT,"ci/w14g2-final-band/FinalBandFromOdd.lean"),
  "wild":(ACCEPT,"continuation-2026-12-09/W10/REPORT.md")}
def get(url):
    with urlopen(url,timeout=30) as r:
        return json.load(r)
def git_id(raw):
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
def fetch(item):
    name,(pin,path)=item
    url=f"{API}/contents/{PREFIX}{path}?ref={pin}"
    result=get(url)
    raw=base64.b64decode(result['content'])
    tree_blob=result['sha']
    resolved=git_id(raw)
    if resolved!=tree_blob:
        # The Contents endpoint follows a symlink but identifies the link's blob.
        pointer=base64.b64decode(get(f"{API}/git/blobs/{tree_blob}")['content'])
        assert git_id(pointer)==tree_blob
        import posixpath
        target=posixpath.normpath(posixpath.join(posixpath.dirname(PREFIX+path),pointer.decode()))
        via=get(f"{API}/contents/{target}?ref={pin}")
        assert via["sha"]==resolved and base64.b64decode(via["content"])==raw
    else:
        target=PREFIX+path
    return name,raw.decode(),{"path":PREFIX+path,"pin":pin,"path_blob":tree_blob,"resolved_path":target,
                              "resolved_blob":resolved,"sha256":hashlib.sha256(raw).hexdigest()}
def check_survivors(csv_bytes):
    candidates=set()
    discriminants=[]
    for row in csv.DictReader(io.StringIO(csv_bytes)):
        D=int(row["signed_D"])
        v=abs(D)//4 if not D%4 else abs(D)
        assert all(e==1 for e in factorint(v).values())
        assert D%4==1 or (D%4==0 and (D//4)%4 in (2,3))
        product=1
        for p in primerange(2,140):
            if kronecker_symbol(D,p)==-1: product*=p
        c=abs(D)*product
        assert abs(D)==int(row['conductor']) and product==int(row['suppression_product']) and c==int(row['N_y'])
        assert int(row['next_nonresidue'])==next(p for p in primerange(140,200) if kronecker_symbol(D,p)==-1)
        candidates.update(range(c,10**11+1,c))
        discriminants.append(D)
    assert len(discriminants)==len(set(discriminants))==9 and len(candidates)==11
    record_max=139
    points=[]
    for n in sorted(candidates):
        orders,coords=local_cyclic_coordinates(n)
        lattice=diag(*orders)
        for p in primerange(2,200):
            if n%p:
                lattice=hermite_normal_form(lattice.row_join(Matrix(coords(p))))
                if abs(lattice.det())==1:
                    break
        else:
            raise ValueError(n)
        points.append({"n":n,"G":p,"new_record_given_prior_139":p>record_max})
        record_max=max(record_max,p)
    assert [(r['n'],r['G']) for r in points if r['new_record_given_prior_139']]==[(37764610555,149),(48194014340,157),(83441524724,167)]
    return {"signed_discriminants":discriminants,"pointwise_candidates":points}
if __name__=="__main__":
    with ThreadPoolExecutor(4) as pool:
        parts=list(pool.map(fetch,sources.items()))
    s={n:body for n,body,_ in parts}
    assert s['w03_cpp']==s['w04_cpp']
    assert "wheel={2,3,5,7,11,13,17,19}" in s['w04_cpp'] and "y<19" in s['w04_cpp']
    for c in [19,97,127]: assert re.search(r"quadratic_conductor [0-9]+ "+str(c)+r" ",s['w03_driver'])
    assert "quadratic_conductor 100000000000 139" in s['w04_driver']
    assert "y=139" in s['w04_log'] and "feasible=9" in s['w04_log']
    assert "p<=y" in s['pilot'] and "prefix=[2,3,5,7]" in s['pilot']
    assert re.search(r"for\(const p of prefix\)if\(p<=y",s['pilot'])
    assert "ps=[p for p in primes(y) if W%(8 if p==2 else p)==0]" in s['generator']
    assert "ts=[p for p in primes(y) if p not in ps]" in s['generator']
    assert "(hd : K ∣ S)" in s['wheel']
    assert "(hnd : (ps++ts).Nodup)" in s['consumer'] and "p∈ps++ts ↔ p.Prime ∧ p≤y" in s['consumer']
    assert "b8_0_7507nodup b8_0_7507primeComplete" in s['final'] and "finalEmpty (costAtSmallerCutoff χ (by decide : 97≤167) hd)" in s['final']
    assert "p in {3,5,7,11,13,17,19,23,29,31}" in s['wild']
    print(json.dumps({"status":"PASS","pinned_sources":{n:i for n,_,i in parts},
        "W03_W04_wheel_max_prime":19,"W03_cutoffs":[19,97,127],"W04_cutoff":139,
        "pilot_prefix": [2,3,5,7],"pilot_cutoffs":[2,7,13,31,47,97,139],
        "finite_quadratic_cutoffs":[2,3,5,7,13,29,71,97],"final_all_order_cutoff":167,
        "W04_receipt_crosscheck":check_survivors(s["w04_survivors"])},indent=2))
