#!/usr/bin/env python3
"""Validate original receipts, bind sources, rerun the pilot and archive."""
import hashlib,json,pathlib,shutil,subprocess,sys,tempfile,zipfile
P=pathlib.Path
report,prior,materialized,control,receipts,out=map(P,sys.argv[1:])
stage=out/"package";stage.mkdir()
def digest(b):return hashlib.sha256(b).hexdigest()
def sha(p):return digest(p.read_bytes())
def need(ok,msg):
    if not ok:raise ValueError(msg)
def put(p,b):p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
def copy(p,q):put(q,p.read_bytes())
def member(z,n):
    hits=[x for x in z.namelist() if x==n or x.endswith("/"+n)]
    need(len(hits)==1,"receipt member "+n);return z.read(hits[0])
pins=json.loads((report/"pins.json").read_text())
allowed={"propext","Classical.choice","Quot.sound"}
proof=stage/"proof"
for n in ("Report.tex","Report.pdf","README.md","CLAIM-LEDGER.md","pins.json","reproduce.sh","package.py"):
    copy(report/n,stage/n)
for w,id,h,c,run,count in pins:
    p=receipts/(w+".zip");need(sha(p)==h,"receipt digest "+w)
    with zipfile.ZipFile(p) as z:need(z.testzip() is None,"receipt CRC "+w)
    copy(p,stage/"receipts"/p.name)
for n in ("lean-toolchain","lakefile.lean","FM06/PrimeOrder.lean","FM06/InverseObstruction.lean"):
    copy(materialized/"lean"/n,proof/n)
with zipfile.ZipFile(receipts/"w06.zip") as z:
    v=json.loads(member(z,"verdict.json"))
    need(v["kernel_checked_targets"]==5 and v["workflow_commit"]==pins[0][3],"W06 verdict")
    need(len(v["axioms"])==5 and all(set(a)<=allowed for a in v["axioms"].values()),"W06 axioms")
    for n in ("PrimeOrder.lean","InverseObstruction.lean"):
        need(sha(proof/"FM06"/n)==v["source_sha256"][n],"W06 source "+n)
    put(proof/"W06Audit.lean",member(z,"Audit.lean"))
copy(control/"lean_gate.py",proof/"w06-audit.py")
with zipfile.ZipFile(receipts/"w07.zip") as z:
    v=json.loads(member(z,"verdict.json"))
    need(v["commit"]==pins[1][3] and v["kernel_checked_targets"]==34,"W07 verdict")
    i=json.loads(member(z,"export-inventory.json"))
    need(i["sha256"]=="efa92cc6d7b817665c562f50142a17e4decafe3a287023655146f02f6fb65570","W07 export")
    need(set(i["roots"])==set(v["axioms"]) and set(i["axiom_declarations"])==allowed,"W07 inventory")
    need(b"Lean default kernel accepts the solution" in member(z,"stock.log") and b"con-ron: accepted 56550 declarations (--verified)" in member(z,"con-ron.log"),"W07 replay")
    need(b": OK" in member(z,"after-stock.log") and b": OK" in member(z,"after-con-ron.log"),"W07 export hash")
    put(proof/"ConductorReduction.lean",member(z,"ConductorReduction.lean"))
    copy(prior/"audit.py",proof/"w07-audit.py")
    need(sha(proof/"ConductorReduction.lean")==v["source_sha256"] and sha(proof/"w07-audit.py")==v["audit_sha256"],"W07 source identity")
for j,name in [(2,"CertificateBridge.lean"),(3,"CoordinateRank.lean")]:
    w,id,h,c,run,count=pins[j]
    with zipfile.ZipFile(receipts/(w+".zip")) as z:
        v=json.loads(member(z,"verdict.json"))
        need(v["commit"]==c and v["kernel_checked_targets"]==count and len(v["axioms"])==count,"verdict "+w)
        need(all(set(a)<=allowed for a in v["axioms"].values()),"axioms "+w)
        put(proof/name,member(z,name));put(proof/(w+"-audit.py"),member(z,"audit.py"))
        need(sha(proof/name)==v["source_sha256"] and sha(proof/(w+"-audit.py"))==v["audit_sha256"],"source identity "+w)
        if j==3:
            put(proof/"lake-manifest.json",member(z,"lake-manifest.json"))
            src_manifest=member(z,"source.sha256").decode().splitlines()
expected={"FM06/PrimeOrder.lean","FM06/InverseObstruction.lean","ConductorReduction.lean","CertificateBridge.lean","CoordinateRank.lean"}
seen=set()
for line in src_manifest:
    h,n=line.split(maxsplit=1);need(n in expected and n not in seen,"source inventory")
    need(sha(proof/n)==h,"source hash "+n);seen.add(n)
need(seen==expected,"source coverage")
cert="0f0e2132a8b748e882db564123def1af8c236116a074cd122f8d4b67fffa1842"
with zipfile.ZipFile(receipts/"w13.zip") as z:
    v=json.loads(member(z,"verdict.json"))
    need(v["status"]=="PASS" and v["total_certificates"]==2604 and v["comparisons"]==7812 and len(v["negative_controls"])==8,"pilot")
    need(v["cutoffs"]==[7,13,31,47] and v["cap"]==512 and v["certificates_sha256"]==cert,"scope")
    need([(x["full"],x["deficient"],x["minimal_moduli"]) for x in v["summaries"]]==[(639,12,6),(651,0,0),(651,0,0),(651,0,0)],"counts")
    need(v["summaries"][0]["minimal_list"]==[126,150,210,315,399,434],"minima")
    need(member(z,"commit.txt").decode().strip()==pins[4][3],"pilot commit")
    seen=set()
    for line in member(z,"SHA256SUMS").decode().splitlines():
        h,n=line.split(maxsplit=1);need(n not in seen and P(n).name==n,"manifest")
        b=member(z,n);need(digest(b)==h,"pilot file "+n);put(stage/"pilot-evidence"/n,b);seen.add(n)
    need(seen=={"PROTOCOL.md","certificates.jsonl","commit.txt","cpp-13.csv","cpp-31.csv","cpp-47.csv","cpp-7.csv","environment.txt","harness.cpp","odd_harmonic.cpp","pilot.py","verdict.json"},"pilot inventory")
    for n in ("PROTOCOL.md","harness.cpp","odd_harmonic.cpp","pilot.py"):copy(stage/"pilot-evidence"/n,stage/"pilot"/n)
    need(sha(stage/"pilot-evidence"/"certificates.jsonl")==cert,"cert bytes")
    need(sha(stage/"pilot"/"odd_harmonic.cpp")=="c36f44f53419859ad338678a900872cb2d72152a6b0885d6ca413b3a091c87bb","C++ source")
with tempfile.TemporaryDirectory() as td:
    b=P(td);shutil.copytree(stage/"pilot",b/"src");work=b/"src"
    for y in (7,13,31,47):subprocess.run(["g++","-std=c++17","-O2","-pthread",f"-DCUTOFF={y}","harness.cpp","-o",f"full-{y}"],cwd=work,check=True)
    subprocess.run([sys.executable,"pilot.py","--out",str(b/"results"),"--harness-dir",str(work)],cwd=work,check=True)
    need(sha(b/"results"/"certificates.jsonl")==cert,"fresh pilot digest")
    copy(b/"results"/"verdict.json",stage/"fresh-pilot-verdict.json")
files=sorted(p for p in stage.rglob("*") if p.is_file())
(stage/"SHA256SUMS").write_text("".join(f"{sha(p)}  {p.relative_to(stage)}\n" for p in files))
with zipfile.ZipFile(out/"Reproducibility.zip","w",compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for p in sorted(p for p in stage.rglob("*") if p.is_file()):
        info=zipfile.ZipInfo(str(p.relative_to(stage)),date_time=(2026,12,9,0,0,0))
        info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
        z.writestr(info,p.read_bytes(),compresslevel=9)
with zipfile.ZipFile(out/"Reproducibility.zip") as z:
    need(z.testzip() is None,"package CRC")
    need(set(z.namelist())=={str(p.relative_to(stage)) for p in stage.rglob("*") if p.is_file()},"inventory")
    for line in z.read("SHA256SUMS").decode().splitlines():
        h,n=line.split("  ",1);need(digest(z.read(n))==h,"package "+n)
print("PASS: original receipt identities, exact proof sources, fresh pilot, complete package manifest")
