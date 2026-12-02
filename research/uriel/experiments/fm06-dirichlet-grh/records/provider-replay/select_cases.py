"""Select graph-bounded dependencies reproducibly after the proof-body source survey."""
import argparse
from pathlib import Path
import json
from provider_restore import FIRST,HEADERS,closure,load,sha,write
from replay_branches import CHILD

def select(work,headers,limit):
    assert sha(headers)==HEADERS
    graph=dict(map(json.loads,headers.open()))
    survey=load(work/"candidate-branches.json")
    assert survey["first"]==FIRST
    result=[r for r in survey["candidates"] if r["all_source_name_matches"]==1 and r["closure"]<=limit]
    assert len({r["name"] for r in result})==len(result)
    label=str(limit)
    used=set()
    for row in result:
        deps=closure(graph,row["owner"]);assert row["closure"]==len(deps)
        used.update(deps)
    write(work/("branches-"+label+".json"),result)
    write(work/("modules-"+label+".json"),sorted(used))
    (work/"first-child-modules.json").write_text(json.dumps(sorted(closure(graph,CHILD)),indent=1,ensure_ascii=False)+"\n")
    return len(result),len(used)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--work",type=Path,required=True);p.add_argument("--headers",type=Path,required=True)
    p.add_argument("--limit",type=int,default=500)
    a=p.parse_args();print(select(a.work,a.headers,a.limit))
