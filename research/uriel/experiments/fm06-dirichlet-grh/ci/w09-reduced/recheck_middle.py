#!/usr/bin/env python3
"""W09: independent formulation of the twelve-cell Arb arithmetic.
This rechecks the numerical hypotheses, not the explicit formula itself."""
import argparse,json,hashlib,math
from decimal import Decimal
from pathlib import Path
from zipfile import ZipFile
import flint
from flint import arb as R, acb, arb_series,ctx
SCALE=10**12
def need(ok,msg):
    if not ok:raise ValueError(msg)
def up(v):return int((v*SCALE).upper().ceil().unique_fmpz())
def down(v):return int((v*SCALE).lower().floor().unique_fmpz())
def primes(n):
    s=bytearray(b"\1")*(n+1);s[0]=s[1]=0
    for p in range(2,math.isqrt(n)+1):
        if s[p]:s[p*p::p]=b"\0"*len(s[p*p::p])
    return [p for p in range(2,n+1) if s[p]]
def logder(s):
    v=arb_series([s,1]).zeta()
    d=v[1]/v[0]
    return d,2*v[2]/v[0]-d*d
def psi1(s):
    z=acb(s).polygamma(1)
    need(z.imag.contains(0),"non-real trigamma enclosure")
    return z.real
def cost_row(row,c,ps):
    lo,hi,a=map(lambda k:R(str(row[k])),("L_lo","L_hi","a"))
    need(0<a<1 and lo<hi,"cell domain")
    x=c*lo**2;nx=int(x.floor().unique_fmpz());need(R(nx)<x<R(nx+1),"integer boundary")
    need(nx<ps[-1],"prime sieve bound")
    sig=1+a;lx=x.log();K=2*x.sqrt()/(2*a+1);E=x**(-a);cf=K/2+E*lx
    k=0;prod=1
    for p in ps:
        z=R(prod*p).log()
        if z>hi:break
        need(z<=hi,"ambiguous primorial comparison")
        prod*=p;k+=1
    need(k==row["kmax"],"primorial mismatch")
    phi1=R(0);phi2=R(0);coarse=[];paired=[];quad=[]
    for p in ps:
        if p>nx:break
        t=R(p);lp=t.log();z=t**(-sig)
        z1=z/(1-z);z2=z/(1-z)**2
        phi1+=lp*z1;phi2+=lp**2*z2
        # Infinite geometric series, including exactly its odd-index terms.
        F=lp*((K+E*lx)*z1+E*lp*z2)
        O=lp*((K+E*lx)*z/(1-z*z)+E*lp*z*(1+z*z)/(1-z*z)**2)
        first=[lp*(K+E*(j*lp+lx))*z**j for j in (1,2)]
        power=p;j=1
        while power<=nx:
            h=R(power)/x
            w=lp*h**a*(-h.log())
            F+=w
            if j%2:O+=w
            if j<=2:first[j-1]+=w
            power*=p;j+=1
        w1,w2=first
        need(w2>0,"positive second coefficient")
        peak=2*w1 if w1>=4*w2 else w1+2*w2+w1*w1/(8*w2)
        # Both paired and odd-parity bounds are valid upper bounds.
        Q=(peak+2*(F-w1-w2)).min(2*F)
        Qodd=(2*O).min(Q)
        coarse.append(up(F.max(2*F-cf*lp)))
        paired.append(up(F.max(Q-cf*lp)))
        quad.append(up(F.max(Qodd-cf*lp)))
    def top(v):return R(sum(sorted(v,reverse=True)[:k]))/SCALE
    tops=list(map(top,(coarse,paired,quad)))
    dz,ddz=logder(-a);ds,dds=logder(sig)
    ztriv=x**(-2)/(2-a)**2/(1-x**(-2));logpi=R.pi().log()
    result=[]
    for parity in (0,1):
        u=(parity-a)/2;v=(sig+parity)/2
        base=K*(-logpi+1/sig+1/a+(sig/2).digamma()/2+v.digamma()/2-2*phi1)
        base+=E*(ddz+dz*lx+psi1(u)/4-psi1(v)/4+
                 (-logpi+u.digamma()/2+v.digamma()/2)*lx+dds-2*phi2+(-ds-2*phi1)*lx)
        base+=ztriv-x**(-parity)/(parity-a)**2
        lhs=x/sig**2-base-cf*hi
        coarse_margin=down(lhs-tops[0]);paired_margin=down(lhs-tops[1])
        parity_margin=down(lhs-tops[2]) if parity==1 else paired_margin
        need(coarse_margin>0 and paired_margin>0 and parity_margin>0,"nonpositive cell")
        result.append({"parity":parity,"coarse_lower":coarse_margin,"paired_lower":paired_margin,
                       "prime_order_parity_lower":parity_margin})
    return {"L_lo":str(row["L_lo"]),"L_hi":str(row["L_hi"]),"a":str(row["a"]),"k":k,"floor_x":nx,"margins":result}
def main():
    ap=argparse.ArgumentParser();ap.add_argument("--inputs",type=Path,required=True);ap.add_argument("--archived",type=Path,required=True);ap.add_argument("--out",type=Path,required=True)
    args=ap.parse_args();ctx.prec=256;ctx.cap=3
    need(hashlib.sha256(args.inputs.read_bytes()).hexdigest()=="e59718c792a7a617e1261ba7f2216e05015bc74c6be3c0c56ae61b5156bb656c","input archive identity")
    with ZipFile(args.inputs) as z:
        raw=z.read("bach-notes/thm3/scan_16.1181_100.0000.json")
        rows=json.loads(raw,parse_float=Decimal)["rows"]
    old=json.loads(args.archived.read_text())
    need(len(rows)==18 and len(old["intervals"])==18,"original interval count")
    chosen=rows[:12];need(len(chosen)==12,"retained interval count")
    need(all(a["L_hi"]==b["L_lo"] for a,b in zip(chosen,chosen[1:])),"cell gap")
    need(R(str(chosen[0]["L_lo"]))<R(10000001).log(),"finite overlap")
    need(R(str(chosen[-1]["L_hi"]))>58,"tail overlap")
    c=2/R(3).log()**2;ps=primes(20000)
    # Negative controls exercise the same analytic-cell input conditions.
    def reject(name,fn):
        try:fn()
        except ValueError:return name
        raise ValueError("negative control accepted: "+name)
    def continuity(z):
        need(all(a["L_hi"]==b["L_lo"] for a,b in zip(z,z[1:])),"cell gap")
    def overlap(z,B):
        need(R(str(z[0]["L_lo"]))<R(B+1).log(),"finite overlap")
    gap=[dict(r) for r in chosen];gap[0]["L_hi"]-=Decimal("0.01")
    bad=dict(chosen[0]);bad["a"]=Decimal(0)
    controls=[reject("missing cell",lambda:continuity(chosen[:1]+chosen[2:])),
              reject("endpoint gap",lambda:continuity(gap)),
              reject("insufficient finite frontier",lambda:overlap(chosen,9000000)),
              reject("zero smoothing parameter",lambda:cost_row(bad,c,ps))]
    continuity(chosen);overlap(chosen,10000000)
    result=[]
    for idx,row in enumerate(chosen,1):
        before=old["intervals"][idx-1]
        for key in ("L_lo","L_hi","a"):need(Decimal(str(before[key]))==row[key],"row pin")
        q=cost_row(row,c,ps);q["cell"]=idx
        for k,m in enumerate(q["margins"]):
            m["archived_coarse_lower"]=before["margin_lower_numerators"][k]
            m["archived_paired_lower"]=before["paired_margin_lower_numerators"][k]
            need(abs(m["coarse_lower"]-m["archived_coarse_lower"])<=1,"coarse reproduction drift")
            need(abs(m["paired_lower"]-m["archived_paired_lower"])<=1,"paired reproduction drift")
            need(m["prime_order_parity_lower"]>=m["paired_lower"]-1,"parity bound worsened")
        result.append(q)
    result={"status":"PASS","precision_bits":ctx.prec,"flint_version":flint.__version__,"denominator":SCALE,
            "input_json_sha256":hashlib.sha256(raw).hexdigest(),"cells":result,"negative_controls_rejected":controls,"finite_frontier_candidate":10000000,
            "min_paired_even":min(q["margins"][0]["paired_lower"] for q in result),
            "min_paired_odd":min(q["margins"][1]["paired_lower"] for q in result),
            "min_quadratic_odd":min(q["margins"][1]["prime_order_parity_lower"] for q in result),
            "scope":"Directed numerical inequalities only; conditional on explicit formula and prime-order parity reduction; not GRH, formal full finite envelope or specialist review."}
    args.out.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))
if __name__=="__main__":main()
