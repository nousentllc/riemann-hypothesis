import sys,json,subprocess,hashlib,shutil
from pathlib import Path
parts,out,build=map(Path,sys.argv[1:4])
B=int(sys.argv[4]);y=int(sys.argv[5]);groups=int(sys.argv[6]);width=int(sys.argv[7])
prefix=sys.argv[8];records=[];roots=set();pos=3
for k in range(groups):
    matches=list(parts.glob(prefix+f"-{B}-{y}-{k}-*"));assert len(matches)==1,(k,matches)
    d=matches[0]; tmp=out/f"expected-{k}";tmp.mkdir()
    subprocess.run(["sha256sum","-c","SHA256SUMS"],cwd=d,check=True,stdout=subprocess.DEVNULL)
    subprocess.run(["node",str(out/"generate.js"),str(B),str(y),str(k),str(groups),str(width),str(tmp)],check=True)
    plan=json.loads((tmp/"plan.json").read_text());v=json.loads((d/"verdict.json").read_text())
    assert v["status"]=="PASS" and plan==v["plan"]==json.loads((d/"plan.json").read_text())
    assert (plan["B"],plan["y"],plan["k"],plan["groups"],plan["width"])==(B,y,k,groups,width)
    assert plan["lo"]==pos and plan["hi"]>=pos;pos=plan["hi"]+1
    assert set(v["roots"])=={r["name"] for r in plan["roots"]} and not roots.intersection(v["roots"]);roots.update(v["roots"])
    for name in ("OddScaleCommon.lean","OddExecution.lean","OddBudget.lean","FastRouting.lean","FastArithmetic.lean","ScalableArithmetic.lean","RawBridge.lean","RawArithmetic.lean","Interpretation.lean","CoordinateRank.lean","CertificateBridge.lean","ConductorReduction.lean"):
        assert (out/name).read_bytes()==(d/name).read_bytes(),name
    for part in ("data","proof"):
        m=plan[part+"Module"]
        assert (d/(m+".lean")).read_bytes()==(tmp/(m+".lean")).read_bytes()
        assert hashlib.sha256((d/(m+".lean")).read_bytes()).hexdigest()==v["source_sha256"][part]
        assert hashlib.sha256((d/(m+".olean")).read_bytes()).hexdigest()==v["olean_sha256"][part]
        shutil.copy2(d/(m+".olean"),build/(m+".olean"))
    records.append({"plan":{k:v for k,v in plan.items() if k not in ("roots","shards")},"root_count":len(v["roots"]),"source_sha256":v["source_sha256"],"olean_sha256":v["olean_sha256"],"resources":v["resources"],"shard_count":len(plan["shards"])})
assert pos==B+1
tag=f"B{B}Y{y}"
def cover(xs):
    if len(xs)==1:return "exact "+xs[0]["plan"]["namespace"]+".excluded (by omega) (by omega) χ hl hl3 ho hp"
    m=len(xs)//2
    return f"by_cases hcut : f < {xs[m]['plan']['lo']}\n· "+cover(xs[:m]).replace("\n","\n  ")+"\n· "+cover(xs[m:]).replace("\n","\n  ")
L=["import "+r["plan"]["proofModule"] for r in records]+[f"namespace FM06.OddScale.{tag}","open FM06.Obstruction FM06.OddExecution","set_option maxHeartbeats 0","set_option maxRecDepth 100000"]
L.append(f"theorem completeOdd {{f l : ℕ}} [NeZero f] (hf : f≤{B}) (χ : DirichletCharacter ℂ f) (hl : l.Prime) (hl3 : 3≤l) (ho : orderOf χ=l) (hp : χ.IsPrimitive) : {B}<obstructionCost f {y} χ := by\n  have hf3 := (conductorCandidate χ hl hl3 ho hp).1\n  "+cover(records).replace("\n","\n  "))
L+=["#print axioms completeOdd",f"end FM06.OddScale.{tag}"]
(out/"OddScaleAll.lean").write_text("\n\n".join(L)+"\n")
(out/"assembly-plan.json").write_text(json.dumps({"B":B,"y":y,"groups":groups,"width":width,"records":records,"part_root_count":len(roots),"scope":"Complete concrete odd-order conductor exclusion at fixed B,y"},indent=2)+"\n")
