#!/usr/bin/env python3
"""Freeze the six strict records, generate untrusted upper/lower witnesses."""
import argparse,hashlib,json,math
from pathlib import Path
R=[(3,2),(4,3),(6,5),(12,7),(20,11),(24,13)]
def prime(p):return p>=2 and all(p%d for d in range(2,math.isqrt(p)+1))
def eligible(n,y):return [p for p in range(2,y+1) if prime(p) and math.gcd(p,n)==1]
def closure(n,y):
    rows={1:[]};todo=[1]
    for a in todo:
        for p in eligible(n,y):
            b=a*p%n
            if b not in rows:rows[b]=rows[a]+[p];todo.append(b)
    for b,w in rows.items():
        if math.prod(w)%n!=b or any(p not in eligible(n,y) for p in w):raise ValueError("invalid word")
    return rows
def lookup(rows,fmt,default):
    return "(fun b => "+"".join("if b = %d then %s else "%(b,fmt(v)) for b,v in sorted(rows.items()))+default+")"
def ls(w):return "["+",".join(map(str,w))+"]"
def main():
    ap=argparse.ArgumentParser();ap.add_argument("--out",type=Path,required=True);a=ap.parse_args()
    lines=["import RecordBridge","namespace FM06.RecordPilot","open FM06.Envelope FM06.Obstruction",
      "set_option maxHeartbeats 0","set_option maxRecDepth 10000",
      "def recordRows : List (ℕ × ℕ) := [(3,2),(4,3),(6,5),(12,7),(20,11),(24,13)]",
      "def missingLower : LowerData := ⟨[],fun _ => 0,0⟩"]
    upper={};assigned={};lower={}
    for n in range(3,64):
        row=max(r for r in R if r[0]<=n);assigned[n]=row
        data=closure(n,row[1])
        if set(data)!={b for b in range(n) if math.gcd(b,n)==1}:raise ValueError("upper failed "+str(n))
        upper[n]=data
        lines.append(f"def w_{n} : ℕ → List ℕ := "+lookup(data,ls,"[]"))
    for n,y in R:
        keys=sorted(closure(n,y-1));units=[b for b in range(n) if math.gcd(b,n)==1]
        outsider=next(b for b in units if b not in keys)
        inv={b:pow(b,-1,n) for b in keys}
        if 1 not in keys or any(inv[b] not in keys or any(b*c%n not in keys for c in keys) for b in keys):raise ValueError("lower subgroup")
        lower[n]={"keys":keys,"inverse":inv,"outsider":outsider}
        lines.append(f"def d_{n} : LowerData := LowerData.mk {ls(keys)} {lookup(inv,str,'0')} {outsider}")
    lines+=["def assign : ℕ → ℕ × ℕ",*[f"  | {n} => ({r[0]},{r[1]})" for n,r in assigned.items()],"  | _ => (0,0)",
      "def words : ℕ → ℕ → List ℕ",*[f"  | {n} => w_{n}" for n in upper],"  | _ => fun _ => []",
      "def lowers : ℕ → LowerData",*[f"  | {n} => d_{n}" for n in lower],"  | _ => missingLower"]
    cases=[
      ("upperPositive","upperCheck 24 13 w_24",True),
      ("lowerPositive","lowerCheck 24 12 d_24",True),
      ("badOutsider","lowerCheck 24 12 {d_24 with outsider := 1}",False),
      ("badInverse","lowerCheck 24 12 {d_24 with inverse := fun _ => 0}",False),
      ("tooLargeLowerCutoff","lowerCheck 24 13 d_24",False),
      ("tooSmallUpperCutoff","upperCheck 24 12 w_24",False),
      ("missingUpper","envelopeCheck 63 recordRows assign (fun n => if n = 24 then fun _ => [] else words n) lowers",False),
      ("missingRecord","envelopeCheck 63 recordRows.tail assign words lowers",False),
      ("acceptedEnvelope","envelopeCheck 63 recordRows assign words lowers",True)]
    for name,expr,v in cases:lines.append(f"theorem {name} : {expr} = {str(v).lower()} := by decide")
    lines+=["theorem exactRecords : ∀ n, n ≤ 63 → (strictRecord n ↔ ∃ y,(n,y) ∈ recordRows) :=",
      "  (envelopeCheckSound 63 recordRows assign words lowers acceptedEnvelope).1",
      "theorem exactEndpoints : ∀ r ∈ recordRows, leastCutoff r.1 r.2 :=",
      "  (envelopeCheckSound 63 recordRows assign words lowers acceptedEnvelope).2",
      *["#print axioms "+name for name,_,_ in cases],"#print axioms exactRecords","#print axioms exactEndpoints","end FM06.RecordPilot"]
    a.out.mkdir(exist_ok=True,parents=True)
    src=a.out/"RecordPilot.lean";src.write_text("\n".join(lines)+"\n")
    result={"cap":63,"records":R,"moduli":len(upper),"unit_witnesses":sum(map(len,upper.values())),
      "source_sha256":hashlib.sha256(src.read_bytes()).hexdigest(),"controls":[{"name":n,"expected":v} for n,_,v in cases],
      "assigned":assigned,"upper":upper,"lower":lower}
    (a.out/"record-inputs.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({k:v for k,v in result.items() if k not in ("assigned","upper","lower")},indent=2))
if __name__=="__main__":main()
