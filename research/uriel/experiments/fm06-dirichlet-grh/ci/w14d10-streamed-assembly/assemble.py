#!/usr/bin/env python3
import json,pathlib,sys
out=pathlib.Path(sys.argv[1]);limit=int(sys.argv[2])
assert limit in (5,10,20,100)
receipt=json.loads((out/"recovery-receipt.json").read_text())
assert receipt["status"]=="PASS"
rs=receipt["batches"][:limit];assert len(rs)==limit and [r["batch"] for r in rs]==list(range(limit))
lo=rs[0]["lo"]; hi=rs[-1]["hi"];assert lo==3 and hi==2+(10000000-2)*limit*10//1000
tag="B10000000Y167" if limit==100 else f"B10000000Y167Prefix{limit:03d}"
module="OddScaleAll10M" if limit==100 else "OddScale"+tag
def cover(xs):
    if len(xs)==1:return "exact "+xs[0]["root"]+" (by omega) (by omega) χ hl hl3 ho hp"
    m=len(xs)//2
    return f"by_cases hcut : f < {xs[m]['lo']}\n· "+cover(xs[:m]).replace("\n","\n  ")+"\n· "+cover(xs[m:]).replace("\n","\n  ")
L=["import "+r["module"] for r in rs]+[f"namespace FM06.OddScale.{tag}","open FM06.Obstruction FM06.OddExecution","set_option maxHeartbeats 0","set_option maxRecDepth 100000"]
L.append(f"theorem completeOdd {{f l : ℕ}} [NeZero f] (hf : f≤{hi}) (χ : DirichletCharacter ℂ f) (hl : l.Prime) (hl3 : 3≤l) (ho : orderOf χ=l) (hp : χ.IsPrimitive) : 10000000<obstructionCost f 167 χ := by\n  have hf3 := (conductorCandidate χ hl hl3 ho hp).1\n  "+cover(rs).replace("\n","\n  "))
L+=["#print axioms completeOdd",f"end FM06.OddScale.{tag}"]
(out/(module+".lean")).write_text("\n\n".join(L)+"\n")
(out/(module+"-plan.json")).write_text(json.dumps({"B":10000000,"conductor_hi":hi,"cutoff":167,"batches":limit,"module":module,"root":f"FM06.OddScale.{tag}.completeOdd","records":rs},indent=2)+"\n")
print(module)
