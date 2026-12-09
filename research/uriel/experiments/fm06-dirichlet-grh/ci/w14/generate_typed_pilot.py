#!/usr/bin/env python3
"""Generate a small, explicitly bound typed Lean certificate supply.
The generator is untrusted by the Lean soundness theorem. No native_decide."""
import argparse, copy, hashlib, importlib.util, json, math
from pathlib import Path

def need(ok,msg):
    if not ok: raise ValueError(msg)

def facexpr(f):
    return "Factors.mk ["+",".join(str(p) for p,a in f)+"] "+lookup1(f)

def lookup1(pairs):
    return "(fun x => "+"".join(f"if x = {k} then {v} else " for k,v in pairs)+"0)"

def lookup2(pairs):
    return "(fun x z => "+"".join(f"if x = {i} ∧ z = {j} then {v} else " for i,j,v in pairs)+"0)"

def lean_data(c, coords):
    ps=[p for _,p in coords]
    return ("RankData.mk "+lookup1([(p,0 if v is None else v) for p,v in zip(ps,c["roots"])])+
            " "+lookup1([(p,row[0]) for p,row in zip(ps,c["rows"])])+
            " "+lookup2([(p,q,c["rows"][i][1][j]) for i,p in enumerate(ps) for j,q in enumerate(ps)])+
            " "+lookup2([(p,q,c["inverse"][i][j]) for i,p in enumerate(ps) for j,q in enumerate(ps)]))

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--producer",type=Path,required=True)
    ap.add_argument("--out",type=Path,required=True)
    args=ap.parse_args()
    spec=importlib.util.spec_from_file_location("pilot",args.producer)
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
    out=args.out;out.mkdir(parents=True,exist_ok=True)
    cap,y=63,13
    certs=[]
    for n in range(3,cap+1):
        phi=sum(math.gcd(a,n)==1 for a in range(1,n))
        for l,_ in mod.factors(phi):
            if l<=2:continue
            c=mod.produce(n,l,y)
            need(mod.check(c,(n,l,y)) and mod.reference(n,l,y),"non-full pilot tuple")
            certs.append(c)
    extras=[]
    for n,l in [(8,3),(27,3),(49,3),(63,3)]:
        c=mod.produce(n,l,y);need(mod.check(c,(n,l,y)) and mod.reference(n,l,y),"extra")
        extras.append(c)
    by_pair={(c["n"],c["ell"]):c for c in certs+extras}
    lines=["import RawBridge","namespace FM06.TypedPilot","open FM06.Raw FM06.Obstruction",
           "set_option maxHeartbeats 0","set_option maxRecDepth 10000",
           "def invalidData : RankData := ⟨fun _ => 0,fun _ => 0,fun _ _ => 0,fun _ _ => 0⟩"]
    for (n,l),c in sorted(by_pair.items()):
        cs=mod.coordinates(c["factorization"],l)
        lines.append(f"def c_{n}_{l} : RankData := "+lean_data(c,cs))
    lines += ["def emptyFactors : Factors := ⟨[],fun _ => 0⟩",
              "def factors : ℕ → Factors",
              *[f"  | {n} => {facexpr(mod.factors(n))}" for n in range(3,cap+1)],
              "  | _ => emptyFactors",
              "def certificates : ℕ → ℕ → RankData",
              *[f"  | {n}, {l} => c_{n}_{l}" for (n,l),c in sorted(by_pair.items())],
              "  | _, _ => invalidData"]
    cases=[("tame",7,3,13,"(factors 7)","(certificates 7 3)",True),
           ("wild",9,3,13,"(factors 9)","(certificates 9 3)",True),
           ("inactive",8,3,13,"(factors 8)","(certificates 8 3)",True),
           ("wildHigher",27,3,13,"(factors 27)","(certificates 27 3)",True),
           ("tameHigher",49,3,13,"(factors 49)","(certificates 49 3)",True),
           ("mixed",63,3,13,"(factors 63)","(certificates 63 3)",True),
           ("badRoot",7,3,13,"(factors 7)","{ c_7_3 with root := fun _ => 1 }",False),
           ("badCoordinate",7,3,13,"(factors 7)","{ c_7_3 with entry := fun _ _ => 3 }",False),
           ("badInverse",7,3,13,"(factors 7)","{ c_7_3 with inverse := fun _ _ => 0 }",False),
           ("badLabel",7,3,13,"(factors 7)","{ c_7_3 with label := fun _ => 7 }",False),
           ("badCompositeLabel",7,3,13,"(factors 7)","{ c_7_3 with label := fun _ => 4 }",False),
           ("badProduct",7,3,13,"(Factors.mk [7] (fun _ => 2))","c_7_3",False),
           ("badFactor",63,3,13,"(Factors.mk [63] (fun _ => 1))","c_63_3",False),
           ("missing",7,3,13,"emptyFactors","invalidData",False),
           ("badOrder",7,9,13,"(factors 7)","c_7_3",False),
           ("badWildResidue",9,3,13,"(factors 9)","{ c_9_3 with entry := fun _ _ => 2 }",False),
           ("duplicateKeys",49,3,13,"(Factors.mk [7,7] (fun _ => 1))","c_49_3",False),
           ("zeroExponent",7,3,13,"(Factors.mk [7,2] (fun p => if p = 7 then 1 else 0))","c_7_3",False),
           ("missingFactorWithValidRows",7,3,13,"emptyFactors","c_7_3",False)]
    for name,n,l,y,fac,data,expect in cases:
        lines.append(f"theorem {name} : rawFullCheck {n} {l} {y} {fac} {data} = {str(expect).lower()} := by decide")
    interval_cases=[
        ("missingIntervalFactor","rawIntervalCheck 63 13 (fun n => if n = 5 then emptyFactors else factors n) certificates",False),
        ("missingIntervalRank","rawIntervalCheck 63 13 factors (fun n l => if n = 7 ∧ l = 3 then invalidData else certificates n l)",False)]
    for name,expr,expect in interval_cases:
        lines.append(f"theorem {name} : {expr} = {str(expect).lower()} := by decide")
    cases += [(name,0,0,0,"","",expect) for name,_,expect in interval_cases]
    lines += ["theorem intervalAccepted : rawIntervalCheck 63 13 factors certificates = true := by decide",
              "theorem oddExclusion {n : ℕ} [NeZero n] (hn : n ≤ 63)",
              "    (hq : ∀ f (χ : DirichletCharacter ℂ f), f ≠ 0 → χ.IsPrimitive →",
              "      orderOf χ = 2 → ¬ obstructionCost f 13 χ ∣ n) :",
              "    ¬ generationFails n 13 :=",
              "  boundedGenerationFromRawCertificates 63 n 13 hn factors certificates intervalAccepted hq",
              *["#print axioms "+name for name,*_ in cases],
              "#print axioms intervalAccepted","#print axioms oddExclusion","end FM06.TypedPilot"]
    (out/"TypedPilot.lean").write_text("\n".join(lines)+"\n")
    (out/"pilot-inputs.json").write_text(json.dumps({"cap":cap,"cutoff":13,"tuples":len(certs),"supply_pairs":len(by_pair),"certificates":certs,"extras":extras,"cases":[{"name":x[0],"expected":x[-1]} for x in cases]},indent=2)+"\n")
    print(json.dumps({"cap":cap,"cutoff":13,"tuples":len(certs),"supply_pairs":len(by_pair),"positive_controls":sum(x[-1] for x in cases),"negative_controls":sum(not x[-1] for x in cases),"generated_sha256":hashlib.sha256((out/"TypedPilot.lean").read_bytes()).hexdigest()}))
if __name__=="__main__":main()
