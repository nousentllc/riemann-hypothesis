#!/usr/bin/env python3
"""Generate untrusted square-times-word witnesses, fixed B=63, y=13."""
import argparse,hashlib,json,math
from pathlib import Path
def prime(p):
    return p>=2 and all(p%d for d in range(2,math.isqrt(p)+1))
def witnesses(n,y):
    units=[a for a in range(n) if math.gcd(a,n)==1]
    eligible=[p for p in range(2,y+1) if prime(p) and math.gcd(p,n)==1]
    rows={}
    for a in units:rows.setdefault(a*a%n,(a,[]))
    work=list(rows)
    for b in work:
        a,w=rows[b]
        for p in eligible:
            z=b*p%n
            if z not in rows:
                rows[z]=(a,w+[p]);work.append(z)
    if set(rows)!=set(units):raise ValueError("deficient square quotient "+str(n))
    for b,(a,w) in rows.items():
        if math.gcd(a,n)!=1 or any(p not in eligible for p in w) or a*a*math.prod(w)%n!=b:raise ValueError("bad witness")
    return rows
def lookup(rows,fmt,default):
    return "(fun b => "+"".join("if b = %d then %s else "%(b,fmt(v)) for b,v in sorted(rows.items()))+default+")"
def main():
    ap=argparse.ArgumentParser();ap.add_argument("--out",type=Path,required=True);a=ap.parse_args()
    lines=["import QuadraticBridge","import TypedPilot","namespace FM06.QuadraticPilot",
      "open FM06.Quadratic FM06.Raw FM06.Obstruction FM06.TypedPilot",
      "set_option maxHeartbeats 0","set_option maxRecDepth 10000",
      "def missingSquare : SquareData := ⟨fun _ => 0,fun _ => []⟩"]
    rows={n:witnesses(n,13) for n in range(3,64)}
    for n,rs in rows.items():
        roots=lookup(rs,lambda v:str(v[0]),"0")
        words=lookup(rs,lambda v:"["+",".join(map(str,v[1]))+"]","[]")
        lines.append(f"def s_{n} : SquareData := SquareData.mk {roots} {words}")
    lines+=["def squareSupply : ℕ → SquareData",*[f"  | {n} => s_{n}" for n in rows],"  | _ => missingSquare"]
    cases=[
      ("oddPrime","squareCheck 7 13 s_7",True),
      ("twoPrimary","squareCheck 16 13 s_16",True),
      ("mixed","squareCheck 60 13 s_60",True),
      ("nonunitRoot","squareCheck 7 13 {s_7 with root := fun _ => 0}",False),
      ("invalidPrime","squareCheck 7 13 {s_7 with word := fun _ => [4]}",False),
      ("wrongProduct","squareCheck 7 13 {s_7 with word := fun _ => []}",False),
      ("missingModulus","squareInterval 63 13 (fun n => if n = 5 then missingSquare else squareSupply n)",False),
      ("tooSmallCutoff","squareCheck 24 11 s_24",False),
      ("intervalAccepted","squareInterval 63 13 squareSupply",True)]
    for name,expr,val in cases:lines.append(f"theorem {name} : {expr} = {str(val).lower()} := by decide")
    lines+=["theorem fullGeneration {n : ℕ} [NeZero n] (hn : n ≤ 63) : ¬ generationFails n 13 :=",
      "  boundedGenerationFromAllReferenceCertificates 63 n 13 hn factors certificates squareSupply FM06.TypedPilot.intervalAccepted intervalAccepted",
      *["#print axioms "+n for n,_,_ in cases],"#print axioms fullGeneration","end FM06.QuadraticPilot"]
    a.out.mkdir(exist_ok=True,parents=True)
    src=a.out/"QuadraticPilot.lean";src.write_text("\n".join(lines)+"\n")
    result={"cap":63,"cutoff":13,"moduli":len(rows),"unit_witnesses":sum(map(len,rows.values())),"source_sha256":hashlib.sha256(src.read_bytes()).hexdigest(),"controls":[{"name":n,"expected":b} for n,_,b in cases],"witnesses":rows}
    (a.out/"quadratic-inputs.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({k:v for k,v in result.items() if k!="witnesses"},indent=2))
if __name__=="__main__":main()
