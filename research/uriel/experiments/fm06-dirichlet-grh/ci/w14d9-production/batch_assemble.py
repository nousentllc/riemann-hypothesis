#!/usr/bin/env python3
"""Compile a bounded batch coverage theorem from the actual checked group modules.
This does not assert a full-domain theorem; final imports remain an explicit gate."""
import csv,hashlib,json,pathlib,re,subprocess,sys
base=pathlib.Path(sys.argv[1]); build=pathlib.Path(sys.argv[2]); i=int(sys.argv[3]); assert 0<=i<100
common=base/"common"; out=base/"batch";out.mkdir()
rows=list(csv.DictReader((common/"partition.csv").open()))
assert len(rows)==1000
records=[]; roots=set(); pos=3+(10000000-2)*(10*i)//1000
def sha(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
for k in range(10*i,10*i+10):
    g=base/"groups"/f"g{k:04d}"
    subprocess.run(["sha256sum","-c","SHA256SUMS"],cwd=g,check=True,stdout=subprocess.DEVNULL)
    p=json.loads((g/"plan.json").read_text()); v=json.loads((g/"verdict.json").read_text())
    assert v["status"]=="PASS" and v["plan"]==p and (p["B"],p["y"],p["groups"],p["k"],p["width"])==(10000000,167,1000,k,64)
    assert p["lo"]==pos and p["hi"]==2+(10000000-2)*(k+1)//1000
    pos=p["hi"]+1
    assert set(v["roots"])=={x["name"] for x in p["roots"]} and not roots.intersection(v["roots"])
    roots.update(v["roots"])
    subprocess.run([sys.executable,str(common/"compare_partition.py"),str(g/"plan.json"),str(common/"partition.csv")],check=True)
    for name in ("OddScaleCommon.lean","OddExecution.lean","OddBudget.lean","FastRouting.lean","FastArithmetic.lean","ScalableArithmetic.lean","RawBridge.lean","RawArithmetic.lean","Interpretation.lean","CoordinateRank.lean","CertificateBridge.lean","ConductorReduction.lean"):
        assert (g/name).read_bytes()==(common/name).read_bytes(),name
    for part in ("data","proof"):
        m=p[part+"Module"]
        assert sha(g/(m+".lean"))==v["source_sha256"][part]
        assert sha(g/(m+".olean"))==v["olean_sha256"][part]==sha(build/(m+".olean"))
    records.append({"plan":{k:v for k,v in p.items() if k not in ("roots","shards")},"root_count":len(v["roots"]),"source_sha256":v["source_sha256"],"olean_sha256":v["olean_sha256"],"resources":v["resources"],"shard_count":len(p["shards"])})
assert pos==3+(10000000-2)*(10*i+10)//1000
lo=records[0]["plan"]["lo"]; hi=records[-1]["plan"]["hi"];tag=f"B10000000Y167Batch{i:03d}";module="OddScale"+tag
def cover(xs):
    if len(xs)==1:return "exact "+xs[0]["plan"]["namespace"]+".excluded (by omega) (by omega) χ hl hl3 ho hp"
    m=len(xs)//2
    return f"by_cases hcut : f < {xs[m]['plan']['lo']}\n· "+cover(xs[:m]).replace("\n","\n  ")+"\n· "+cover(xs[m:]).replace("\n","\n  ")
L=["import "+r["plan"]["proofModule"] for r in records]+[f"namespace FM06.OddScale.{tag}","open FM06.Obstruction FM06.OddExecution","set_option maxHeartbeats 0","set_option maxRecDepth 100000"]
L.append(f"theorem excluded {{f l : ℕ}} [NeZero f] (hlo : {lo}≤f) (hhi : f≤{hi}) (χ : DirichletCharacter ℂ f) (hl : l.Prime) (hl3 : 3≤l) (ho : orderOf χ=l) (hp : χ.IsPrimitive) : 10000000<obstructionCost f 167 χ := by\n  "+cover(records).replace("\n","\n  "))
L+=["#print axioms excluded",f"end FM06.OddScale.{tag}"]
src=out/(module+".lean");src.write_text("\n\n".join(L)+"\n")
plan={"batch":i,"B":10000000,"y":167,"lo":lo,"hi":hi,"module":module,"root":f"FM06.OddScale.{tag}.excluded","records":records,"part_root_count":len(roots),"scope":"Exact batch interval only. All ten actual group proof modules imported."}
(out/"batch-plan.json").write_text(json.dumps(plan,indent=2)+"\n")
print(module)
