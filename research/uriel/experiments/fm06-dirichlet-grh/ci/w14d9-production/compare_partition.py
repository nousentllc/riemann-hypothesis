import csv,json,sys
from pathlib import Path
a=json.loads(Path(sys.argv[1]).read_text())
rs=list(csv.DictReader(open(sys.argv[2])))
assert len(rs)==1000 and [int(r["group"]) for r in rs]==list(range(1000))
r={k:int(v) for k,v in rs[a["k"]].items()}
assert a["B"]==10000000 and a["y"]==167 and a["groups"]==1000 and a["width"]==64
for k in ("lo","hi","pairs","bases","labels"):assert a[k]==r[k],(k,a[k],r[k])
assert a["conductors"]==r["slots"] and a["distinctAdmissible"]==r["conductors"]
assert a["minLower"]==r["minlower"] and r["failed"]==0
assert len(a["shards"])==(r["slots"]+63)//64
print("Independent complete C++ partition agrees",a["k"])
