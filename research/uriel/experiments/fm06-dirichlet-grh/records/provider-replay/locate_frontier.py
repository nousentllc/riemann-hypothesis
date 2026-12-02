"""Locate candidate source owners of declaration names reached in stored proof bodies."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
import tarfile
from provider_restore import closure, FIRST, HEADERS, SOURCE, sha, write

TARGET="UpperTheory.LiteratureTheorems.every_character_of_literature_of_vWin"
def discover(work,inputs,headers):
    assert sha(inputs/"provider-source.tar.gz")==SOURCE and sha(headers)==HEADERS
    records={}
    for row in map(json.loads,(work/"first-constants.jsonl").open()):
        records[row["name"]]=row
    paths={TARGET:[]}; queue=[TARGET]; external=set()
    for name in queue:
        if name not in records:
            external.add(name);continue
        for ref in records[name]["value_refs"] or []:
            if ref not in paths:
                paths[ref]=paths[name]+[name]
                queue.append(ref)
    graph=dict(map(json.loads,headers.open()))
    candidates=defaultdict(set);want=defaultdict(set)
    generic={"mk","rec","recOn","casesOn","brecOn","noConfusionType","noConfusion","below","ndrec","toString"}
    for name in external:
        if name.split(".")[0] in {"GlobalTheory","UpperTheory","PositivityTheory","CompanionTheory","GroundTheory","Formalism","ReciprocityTheory","Lemmata","Supplements"}:
            short=name.split(".")[-1]
            if short not in generic and not short.startswith("_"): want[short].add(name)
    declarations=re.compile(rb"(?m)^[ \t]*(?:(?:private|protected|noncomputable|unsafe|public|scoped)\s+)*(?:theorem|lemma|def|abbrev|opaque|axiom|class|structure|inductive|instance)\s+([^\s:({\[=]+)")
    with tarfile.open(inputs/"provider-source.tar.gz","r|gz") as archive:
        for item in archive:
            parts=Path(item.name).parts
            if len(parts)<3 or parts[1]!="src" or not item.isfile() or not item.name.endswith(".lean"):continue
            module=".".join(parts[2:])[:-5]
            body=archive.extractfile(item).read()
            for found in declarations.finditer(body):
                short=found[1].decode().rsplit(".",1)[-1]
                for target in want.get(short,()): candidates[target].add(module)
    direct=set(graph[FIRST]); sizes={}
    output=[]
    for name,owners in sorted(candidates.items()):
        for owner in owners & direct:
            if owner not in sizes:sizes[owner]=len(closure(graph,owner))
            output.append(dict(name=name,owner=owner,closure=sizes[owner],value_path=paths[name]+[name],
                all_source_name_matches=len(owners)))
    output.sort(key=lambda x:(x["closure"],x["name"],x["owner"]))
    write(work/"candidate-branches.json",dict(first=FIRST,target=TARGET,local_reachable=len(paths)-len(external),
          external_names=len(external),names=sorted(external),candidates=output))
    print("candidate pairs",len(output),"smallest",[(r["name"],r["closure"]) for r in output[:12]])
if __name__=="__main__":
    p=argparse.ArgumentParser(); [p.add_argument("--"+s,type=Path,required=True) for s in ("work","inputs","headers")]
    a=p.parse_args();discover(a.work,a.inputs,a.headers)
