import json,re,hashlib,sys
from pathlib import Path
p=Path(sys.argv[1]);plan=json.loads((p/"plan.json").read_text());result={}
allowed={"propext","Quot.sound","Classical.choice"}
def read_roots(source,log,expected):
    s=source.read_bytes();text=log.read_text()
    if re.search(rb'\b(sorry|admit|native_decide)\b',s) or "sorryAx" in text:raise ValueError("untrusted")
    r={}
    for name,nochoice in expected:
        ms=re.findall(r"'"+re.escape(name)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",text)
        if len(ms)!=1:raise ValueError("missing/duplicate "+name)
        ax={v.strip() for v in ms[0].split(",") if v.strip()}
        if not ax<=(allowed-({"Classical.choice"} if nochoice else set())):raise ValueError("axiom "+name+str(ax))
        r[name]=sorted(ax)
    return r
common=read_roots(p/"OddScaleCommon.lean",p/"common.log",[("FM06.OddScale."+n,True) for n in ["PackedBlock","lookup","decode","ShardData","ShardData.factors","ShardData.table","ShardData.supply"]])
for part in ("data","proof"):
    name=plan[part+"Module"]
    result.update(read_roots(p/(name+".lean"),p/(part+".log"),[(r["name"],r["no_choice"]) for r in plan["roots"] if r["module"]==part]))
pos=plan["lo"]
for s in plan["shards"]:
    assert s["lo"]==pos and s["hi"]>=pos and plan["namespace"]+"."+s["theorem"] in result
    pos=s["hi"]+1
assert pos==plan["hi"]+1 and plan["namespace"]+".excluded" in result
assert plan["lo"]==3+(plan["B"]-2)*plan["k"]//plan["groups"] and plan["hi"]==2+(plan["B"]-2)*(plan["k"]+1)//plan["groups"]
def resource(part):
    text=(p/(part+"-resource.log")).read_text()
    def value(k):return float(re.search(re.escape(k)+r":\s*([0-9.]+)",text).group(1))
    return {"user_s":value("User time (seconds)"),"sys_s":value("System time (seconds)"),"max_rss_kib":int(value("Maximum resident set size (kbytes)")),"wall":re.search(r"Elapsed \(wall clock\) time \(h:mm:ss or m:ss\):\s*(.+)",text).group(1)}
print(json.dumps({"status":"PASS","plan":plan,"common_roots":common,"roots":result,
"source_sha256":{part:hashlib.sha256((p/(plan[part+"Module"]+".lean")).read_bytes()).hexdigest() for part in ("data","proof")},
"olean_sha256":{part:hashlib.sha256((p/(plan[part+"Module"]+".olean")).read_bytes()).hexdigest() for part in ("data","proof")},
"resources":{part:resource(part) for part in ("data","proof")},"scope":"Actual kernel-checked odd-conductor exclusion in this exact group only; no full-domain theorem without assembly."},indent=2))
