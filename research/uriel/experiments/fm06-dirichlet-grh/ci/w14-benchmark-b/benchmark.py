#!/usr/bin/env python3
"""Matched kernel proof benchmark, stage B, frozen cap 20000."""
import argparse,copy,hashlib,importlib.util,json,math,os,re,statistics,subprocess,time
from pathlib import Path
def need(ok,msg):
    if not ok:raise ValueError(msg)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def lookup1(pairs):return "(fun x => "+"".join(f"if x = {k} then {v} else " for k,v in pairs)+"0)"
def lookup2(pairs):return "(fun x z => "+"".join(f"if x = {i} ∧ z = {j} then {v} else " for i,j,v in pairs)+"0)"
def factor_expr(f):
    return "(Factors.mk ["+",".join(str(p) for p,a in f)+"] "+lookup1(f)+")"
def rank_expr(c,mod):
    if c["kind"]!="full":return "(RankData.mk (fun _ => 0) (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0))"
    ps=[p for _,p in mod.coordinates(c["factorization"],c["ell"])]
    return ("(RankData.mk "+lookup1([(p,0 if v is None else v) for p,v in zip(ps,c["roots"])])+
            " "+lookup1([(p,row[0]) for p,row in zip(ps,c["rows"])])+
            " "+lookup2([(p,q,c["rows"][i][1][j]) for i,p in enumerate(ps) for j,q in enumerate(ps)])+
            " "+lookup2([(p,q,c["inverse"][i][j]) for i,p in enumerate(ps) for j,q in enumerate(ps)])+")")
def data_module(cap,y,mod,path):
    rows=[];factors={}
    for n in range(3,cap+1):
        # Directly count units, independently of the candidate-order route.
        phi=sum(math.gcd(a,n)==1 for a in range(1,n))
        for l,_ in mod.factors(phi):
            if l<3:continue
            c=mod.produce(n,l,y)
            expect=mod.check(c,(n,l,y))
            need(expect==mod.reference(n,l,y),"reference disagreement")
            factors[n]=c["factorization"];rows.append((c,expect))
    full=next(c for c,expect in rows if expect and len(c["roots"])>0)
    bad=copy.deepcopy(full);bad["inverse"][0][0]=(bad["inverse"][0][0]+1)%bad["ell"]
    try:mod.check(bad,(bad["n"],bad["ell"],y))
    except ValueError:pass
    else:raise ValueError("corruption accepted")
    rows.append((bad,False))
    lines=["import FastRouting","namespace FM06.BenchData","open FM06.Raw FM06.Fast",
      "set_option maxHeartbeats 0","set_option maxRecDepth 100000",
      "structure Case where","  n : ℕ","  ell : ℕ","  cutoff : ℕ","  factors : Factors",
      "  data : RankData","  expected : Bool","def cases : List Case := ["]
    for c,expect in rows:
        n,l=c["n"],c["ell"]
        lines.append(f"  ⟨{n},{l},{y},{factor_expr(factors[n])},{rank_expr(c,mod)},{str(expect).lower()}⟩,")
    lines+= ["]","end FM06.BenchData"]
    path.write_text("\n".join(lines)+"\n")
    return {"cap":cap,"cutoff":y,"relevant_pairs":len(rows)-1,"positive_pairs":sum(v for c,v in rows[:-1]),
        "negative_pairs":sum(not v for c,v in rows[:-1]),"corrupted_controls":1,
        "source_sha256":sha(path),"source_bytes":path.stat().st_size}
def run(name,src,out,limit=180,root=None):
    log=out/(name+".log");tm=out/(name+".time");obj=src.with_suffix(".olean")
    if obj.exists():obj.unlink()
    cmd=["/usr/bin/time","-v","-o",str(tm),"timeout",str(limit),"lean","-o",str(obj),str(src)]
    with log.open("w") as f:r=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT)
    v={"name":name,"command":cmd,"exit":r.returncode,"log_sha256":sha(log),"time_sha256":sha(tm) if tm.exists() else None}
    if obj.exists():v["olean_bytes"]=obj.stat().st_size;v["olean_sha256"]=sha(obj)
    if tm.exists():
        text=tm.read_text()
        for key,pat in [("user_seconds",r"User time \(seconds\): ([\d.]+)"),("system_seconds",r"System time \(seconds\): ([\d.]+)"),("peak_rss_kib",r"Maximum resident set size \(kbytes\): (\d+)"),("elapsed",r"Elapsed \(wall clock\) time .*: ([\d:.]+)")]:
            m=re.search(pat,text);v[key]=m[1] if m else None
    if root and r.returncode==0:
        s=log.read_text()
        match=re.search(r"'"+re.escape(root)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s)
        axioms={x.strip() for x in (match[1] or "").split(",") if x.strip()} if match else set()
        v["axioms"]=sorted(axioms);v["audit_pass"]=bool(match and axioms<={"propext","Quot.sound"} and "sorryAx" not in s)
    else:v["audit_pass"]=r.returncode==0
    print(json.dumps(v),flush=True)
    return v
def main():
    ap=argparse.ArgumentParser();ap.add_argument("--producer",type=Path,required=True);ap.add_argument("--out",type=Path,required=True);ap.add_argument("--cutoff",type=int,choices=(13,139),required=True);a=ap.parse_args()
    spec=importlib.util.spec_from_file_location("producer",a.producer);mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
    a.out.mkdir(parents=True,exist_ok=True);results=[]
    src=Path.cwd()/"BenchmarkData.lean"
    for cap in (20000,):
        for y in (a.cutoff,):
            out=a.out/f"{cap}-{y}";out.mkdir()
            print(f"START generation cap={cap} y={y}",flush=True);start=time.perf_counter();row=data_module(cap,y,mod,src);row["generation_wall_seconds"]=time.perf_counter()-start
            (out/src.name).write_bytes(src.read_bytes());print(json.dumps({"phase":"generation","result":row}),flush=True)
            data=run("data",src,out);row["data"]=data;row["trials"]=[]
            if data["exit"]==0:
                for i,order in enumerate((("raw","fast"),("fast","raw"),("raw","fast")),1):
                    for kind in order:
                        check="rawFullCheck" if kind=="raw" else "fullFast"
                        proof=Path.cwd()/("Benchmark"+kind.title()+".lean")
                        root="FM06.Bench."+kind+"Accepted"
                        proof.write_text("import BenchmarkData\nnamespace FM06.Bench\nopen FM06.Raw FM06.Fast FM06.BenchData\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n"+
                            f"theorem {kind}Accepted : cases.all (fun t => ({check} t.n t.ell t.cutoff t.factors t.data == t.expected)) = true := by decide\n"+
                            f"#print axioms {kind}Accepted\nend FM06.Bench\n")
                        (out/proof.name).write_bytes(proof.read_bytes())
                        v=run(f"{kind}-{i}",proof,out,root=root);v.update(kind=kind,pair=i);row["trials"].append(v)
            row["pass"]=data["exit"]==0 and len(row["trials"])==6 and all(t["exit"]==0 and t["audit_pass"] for t in row["trials"])
            if row["pass"]:
                for kind in ("raw","fast"):
                    q=[t for t in row["trials"] if t["kind"]==kind]
                    cpu=[float(t["user_seconds"])+float(t["system_seconds"]) for t in q]
                    rss=[int(t["peak_rss_kib"]) for t in q]
                    row[kind+"_cpu_median"]=statistics.median(cpu);row[kind+"_cpu_range"]=[min(cpu),max(cpu)]
                    row[kind+"_rss_median_kib"]=statistics.median(rss)
                row["raw_over_fast_cpu_ratio"]=row["raw_cpu_median"]/row["fast_cpu_median"] if row["fast_cpu_median"] else None
            results.append(row)
            (a.out/"verdict.json").write_text(json.dumps({"status":"PARTIAL","results":results},indent=2)+"\n")
    final={"status":"PASS" if all(x["pass"] for x in results) else "INCOMPLETE",
      "scope":"Stage B only, identical certificate workload, fixed cap 20000; separate cutoff job, no routing or integrated block coverage claim",
      "results":results}
    (a.out/"verdict.json").write_text(json.dumps(final,indent=2)+"\n");print(json.dumps(final,indent=2))
    if final["status"]!="PASS":raise SystemExit(2)
if __name__=="__main__":main()
