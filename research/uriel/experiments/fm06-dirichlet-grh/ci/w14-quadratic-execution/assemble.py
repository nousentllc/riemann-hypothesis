#!/usr/bin/env python3
"""Assemble all actual independently checked modules; no status/count-only theorem."""
import sys,json,subprocess,hashlib,shutil
from pathlib import Path
import generate
parts=Path(sys.argv[1]); out=Path(sys.argv[2]); build=Path(sys.argv[3])
# Regenerate exact source and plan from the pinned producer, then compare.
jobs=["pilot"]+[str(i) for i in range(16)]
records=[]; seen=set()
for job in jobs:
    matches=list(parts.glob("fm06-w14-quadratic-execution-"+job+"-*"))
    assert len(matches)==1,(job,matches)
    d=matches[0]; tmp=out/("expected-"+job);tmp.mkdir()
    subprocess.run(["sha256sum","-c","SHA256SUMS"],cwd=d,check=True,stdout=subprocess.DEVNULL)
    generate.make(job,tmp)
    plan=json.loads((tmp/"plan.json").read_text())
    v=json.loads((d/"verdict.json").read_text())
    m=plan["module"]
    assert v["status"]=="PASS" and v["job"]==job and v["module"]==m
    assert (d/"plan.json").read_bytes()==(tmp/"plan.json").read_bytes()
    assert (d/(m+".lean")).read_bytes()==(tmp/(m+".lean")).read_bytes()
    assert v["source_sha256"]==hashlib.sha256((tmp/(m+".lean")).read_bytes()).hexdigest()
    assert set(v["roots"])=={x["name"] for x in plan["roots"]}
    assert not seen.intersection(v["roots"]);seen.update(v["roots"])
    for name in ("WheelArithmetic.lean","SignedEnumerator.lean","QuadraticSemantics.lean","QuadraticFast.lean"):
        assert (d/name).read_bytes()==(out/name).read_bytes()
    # The trusted stock Lean compilation is already witnessed by the actual
    # upstream job; this is not independent export replay.
    shutil.copy2(d/(m+".olean"),build/(m+".olean"))
    records.append({"job":job,"module":m,"source_sha256":v["source_sha256"],
        "olean_sha256":hashlib.sha256((d/(m+".olean")).read_bytes()).hexdigest(),"roots":v["root_count"],
        "targets":v["targets"]})
groups=[x["targets"][0] for x in records[1:]]
assert all(t["band"]==8 and t["A"]==22902 and t["B"]==10000000 and t["y"]==97 and t["W"]==120120 for t in groups)
pos=0
for t in groups:
    assert t["lo"]==pos and t["hi"]>pos
    pos=t["hi"]
assert pos==120120
L=["import "+r["module"] for r in records]
L += ["namespace FM06.QuadraticExecution","open FM06.QuadraticFast FM06.SignedEnumerator","set_option maxHeartbeats 0","set_option maxRecDepth 100000"]
tag=groups[0]["tag"]
def cover(gs):
    if len(gs)==1:return "exact "+gs[0]["tag"]+"cover r (by omega) (by omega)"
    m=len(gs)//2
    return f"by_cases hcut : r < {gs[m]['lo']}\n· "+cover(gs[:m]).replace("\n","\n  ")+"\n· "+cover(gs[m:]).replace("\n","\n  ")
L.append(f"theorem finalCover (r : ℕ) (hr : r<120120) : ∃ lo hi, lo≤r ∧ r<hi ∧ shardPass 120120 22902 10000000 {tag}ps {tag}ts lo hi=true := by\n  "+cover(groups).replace("\n","\n  "))
L.append(f"""theorem finalEmpty : acceptedCandidates 120120 22902 10000000 ({tag}ps.map SignTable.p) ({tag}ts.map SignTable.p) fundamentalBit=[] := by
  apply coveredShardsEmpty {tag}ps {tag}ts (by decide)
  · exact List.all_eq_true.mp {tag}pcheck
  · exact List.all_eq_true.mp {tag}tcheck
  · intro q hq
    exact of_decide_eq_true (List.all_eq_true.mp {tag}period q hq)
  · exact finalCover
#print axioms finalCover
#print axioms finalEmpty
end FM06.QuadraticExecution""")
(out/"QuadAll.lean").write_text("\n\n".join(L)+"\n")
(out/"assembly-plan.json").write_text(json.dumps({"groups":records,"part_root_count":len(seen),"scope":"all eight signed quadratic acceptedCandidates emptiness; no odd or analytic theorem"},indent=2)+"\n")
