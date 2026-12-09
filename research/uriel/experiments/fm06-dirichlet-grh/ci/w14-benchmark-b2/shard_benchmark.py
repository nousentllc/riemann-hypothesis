#!/usr/bin/env python3
"""Stage B2 fixed representative shards of the exact failed Stage B data."""
import argparse,hashlib,json,statistics
from pathlib import Path
from benchmark import run,need
EXPECTED={13:"661ed0085c69176dc7e53b98c3d1f0da34ee7e751b3d83f676adc5b587b8c079",
          139:"c614d37aca3b604e78ab178522d3a1abd3dbb9f21127880daf78f00cad4db9c0"}
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--input",required=True,type=Path);ap.add_argument("--out",required=True,type=Path)
    ap.add_argument("--cutoff",required=True,type=int,choices=(13,139));a=ap.parse_args()
    data=a.input.read_bytes()
    need(hashlib.sha256(data).hexdigest()==EXPECTED[a.cutoff],"Stage B source hash mismatch")
    lines=data.decode().splitlines()
    s=lines.index("def cases : List Case := [")+1;e=lines.index("]",s)
    rows=lines[s:e]
    need(len(rows)==41011,"Stage B row count")
    need(all(x.lstrip().startswith("⟨") and x.endswith(("true⟩,","false⟩,")) for x in rows),"unexpected row encoding")
    a.out.mkdir(parents=True,exist_ok=True)
    results=[]
    for lo,hi in ((0,512),(20480,20992),(40499,41011)):
        out=a.out/f"{lo}-{hi}";out.mkdir()
        src=Path.cwd()/"BenchmarkData.lean"
        src.write_text("\n".join(lines[:s]+rows[lo:hi]+lines[e:])+"\n")
        (out/src.name).write_bytes(src.read_bytes())
        r={"row_start_inclusive":lo,"row_end_exclusive":hi,"rows":hi-lo,
           "negative_expected":sum(x.endswith("false⟩,") for x in rows[lo:hi]),
           "data_sha256":hashlib.sha256(src.read_bytes()).hexdigest(),"data":run("data",src,out),"trials":[]}
        if r["data"]["exit"]==0:
            for i,order in enumerate((("raw","fast"),("fast","raw"),("raw","fast")),1):
                for kind in order:
                    check="rawFullCheck" if kind=="raw" else "fullFast"
                    proof=Path.cwd()/("Benchmark"+kind.title()+".lean")
                    root="FM06.Bench."+kind+"Accepted"
                    proof.write_text("import BenchmarkData\nnamespace FM06.Bench\nopen FM06.Raw FM06.Fast FM06.BenchData\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n"+
                        f"theorem {kind}Accepted : cases.all (fun t => ({check} t.n t.ell t.cutoff t.factors t.data == t.expected)) = true := by decide\n"+
                        f"#print axioms {kind}Accepted\nend FM06.Bench\n")
                    (out/proof.name).write_bytes(proof.read_bytes())
                    q=run(f"{kind}-{i}",proof,out,root=root);q.update(kind=kind,pair=i);r["trials"].append(q)
        r["pass"]=r["data"]["exit"]==0 and len(r["trials"])==6 and all(t["exit"]==0 and t["audit_pass"] for t in r["trials"])
        if r["pass"]:
            for kind in ("raw","fast"):
                q=[t for t in r["trials"] if t["kind"]==kind]
                r[kind+"_cpu_median"]=statistics.median(float(t["user_seconds"])+float(t["system_seconds"]) for t in q)
                r[kind+"_rss_median_kib"]=statistics.median(int(t["peak_rss_kib"]) for t in q)
        results.append(r)
        (a.out/"verdict.json").write_text(json.dumps({"status":"PARTIAL","results":results},indent=2)+"\n")
    final={"status":"PASS" if all(r["pass"] for r in results) else "INCOMPLETE","cutoff":a.cutoff,
           "source_sha256":EXPECTED[a.cutoff],"full_rows":len(rows),"selected_rows":sum(r["rows"] for r in results),
           "scope":"Three prespecified 512-row shards; not full Stage B or full-domain proof.","results":results}
    (a.out/"verdict.json").write_text(json.dumps(final,indent=2)+"\n");print(json.dumps(final,indent=2))
    if final["status"]!="PASS":raise SystemExit(2)
if __name__=="__main__":main()
