"""Named guard, endpoint, exact rounding and least-tested-base controls for the actual adapter."""
import importlib.util
import json
import os
import subprocess
from pathlib import Path
from unittest.mock import patch

from check_export import ENV, LEAN_BIN, WORK, measure, OUT, record, digest
from compare import ADAPTER

N=5455590801
BASES=[
    ("modulus one",1,1,None),("modulus two",2,1,None),("even modulus",12,5,None),
    ("negative modulus",-1,1,None),("negative base",9,-1,None),("zero residue",9,0,None),
    ("base equals modulus",9,9,None),("outside plus one",9,10,None),
    ("outside minus one",9,17,None),("multiple of modulus",9,18,None),
    ("unit plus one",9,1,True),("unit minus one",9,8,True),
    ("square reaches minus one at final index",5,2,True),
    ("nonunit repeated prime power",9,3,False),("nonunit proper factor",15,5,False),
    ("strong liar at two",2047,2,True),("witness at three",2047,3,False),
    ("gcd control passes base two",N,2,True),("gcd control rejects base three",N,3,False)]
WRAP=[(0,False,"below_two"),(1,False,"below_two"),(2,True,"two"),(4,False,"even"),
      (12,False,"even"),(3,True,"conditional_on_witness_bound"),(101,True,"conditional_on_witness_bound"),
      (2047,False,"strong_witness"),(N,False,"gcd")]

def run():
    spec=importlib.util.spec_from_file_location("adapter",ADAPTER)
    a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
    raw=a.strong_probable_prime
    cases=[]
    for label,n,b,expect in BASES:
        try:v=raw(n,b)
        except ValueError:v=None
        if v is not expect:raise ValueError(label)
        name="invalid-input" if v is None else ("passes-base" if v else "compositeness-witness")
        cases.append(dict(command=f"base {n} {b}",label=label,expected=name,status=2 if v is None else 0))
    top=[]
    if 3*691*1481*1777!=N or N%3 or pow(2,4255,N)!=N-1 or (N-1)%4255:
        raise ValueError("Gcd control construction differs")
    for n,v,reason in WRAP:
        result=a.miller(n)
        trace=[]
        def observed(mod,base):
            trace.append(base)
            return raw(mod,base)
        with patch.object(a,"strong_probable_prime",observed):
            traced=a.miller(n)
        if traced!=result or result["accept"]!=v or result["reason"]!=reason:raise ValueError(n)
        if n in (0,1,2,4,12) and trace:raise ValueError("An edge case reached the base loop")
        if n in (3,101) and trace!=list(range(2,min(n-1,result["cutoff"])+1)):
            raise ValueError("Inclusive last base differs")
        if n==N and (trace!=[2] or (result["factor"],result["base"])!=(3,3)):raise ValueError("Early gcd exit")
        if n==2047 and (trace!=[2,3] or result["base"]!=3):raise ValueError("Strong witness exit")
        cases.append(dict(command=f"exact {n}",label=reason,expected="prime-under-Bach" if v else "not-prime",status=0))
        top.append(dict(n=n,reason=reason,accept=v,strong_bases_called=trace,stop_base=result.get("base"),
                        factor=result.get("factor"),cutoff=result.get("cutoff")))
    for invalid in (-1,True,3.5,"3"):
        try:a.miller(invalid)
        except ValueError:continue
        raise ValueError("Expected invalid top-level Python input")
    inputs=WORK/"edge-inputs.txt"
    inputs.write_text("".join(c["command"]+"\n" for c in cases))
    measure("edge-comparison",[LEAN_BIN/"lean","-j1","--run","ReferenceEdges.lean"])
    lines=(OUT/"edge-comparison.stdout").read_text().splitlines()
    if lines!=[f"{c['command']}\t{c['expected']}\t{c['status']}" for c in cases]:raise ValueError("Lean interface differs")
    cli=[]
    for args,out,status in [(["base","2047","2"],"passes-base",0),(["base","9","9"],"invalid-input",2),
                            (["exact",str(N)],"not-prime",0),(["cutoff","3795237"],"16,459",0)]:
        p=subprocess.run([LEAN_BIN/"lean","-j1","--run","MillerReference.lean",*args],cwd=WORK,env=ENV,capture_output=True,text=True)
        if p.returncode!=status or p.stdout.strip()!=out:raise ValueError((args,p.returncode,p.stdout,p.stderr))
        cli.append(dict(command=args,stdout=out,exit=status))
    record("edge-summary",dict(adapter_sha256=digest(ADAPTER),input_sha256=digest(inputs),
        lean_rows_sha256=digest(OUT/"edge-comparison.stdout"),cases=cases,outer_trace=top,cli=cli,
        invalid_python_types=["negative integer","True","float","string"],match=True))
if __name__=="__main__":run()
