"""Freeze bounded provider-root groups and run stock exports sequentially."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from provider_restore import HEADERS, REV, closure, load, sha, write
from replay_branches import STANDARD


def freeze(work,previous):
    source=work/"branches-500.json"
    headers=previous/"w02-graph/import-headers.jsonl"
    assert sha(headers)==HEADERS
    with headers.open() as raw: graph=dict(map(json.loads,raw))
    rows=load(source)
    parts={r["name"]:closure(graph,r["owner"]) for r in rows}
    assert all(len(parts[r["name"]])==r["closure"] for r in rows)
    first=sorted(load(work/"interrupted-index.json")["complete_target_records"].items(),key=lambda v:v[1]["byte_end_exclusive"])[:3]
    prefix_names=[name for name,_ in first]
    groups=[]
    for row in rows:
        name=row["name"]
        if name in prefix_names:continue
        candidates=[(len(g["modules"]&parts[name]),-len(g["modules"]|parts[name]),-index,index)
            for index,g in enumerate(groups) if len(g["rows"])<3 and len(g["modules"]|parts[name])<=500]
        if candidates:group=groups[max(candidates)[-1]]
        else:
            group={"rows":[],"modules":set()}
            groups.append(group)
        group["rows"].append(row)
        group["modules"].update(parts[name])
    plan=dict(provider=REV,source_sha256=sha(source),headers_sha256=HEADERS,
              first_three=prefix_names,max_group_roots=3,max_project_imports=500,groups=[])
    all_names=list(prefix_names)
    for index,group in enumerate(groups,1):
        key=f"bounded-{index:02d}"
        names=[r["name"] for r in group["rows"]]
        f=work/f"branches-{key}.json"
        if f.exists():
            if load(f)!=group["rows"]:raise ValueError("Frozen group changed")
        else:write(f,group["rows"])
        plan["groups"].append(dict(key=key,names=names,project_imports=len(group["modules"]),selection_sha256=sha(f)))
        all_names.extend(names)
    assert len(all_names)==len(set(all_names))==len(rows)==25
    path=work/"bounded-provider-plan.json"
    if path.exists():
        if plan!=load(path):raise ValueError("Previous matched-input plan differs")
    else:write(path,plan)
    return plan


def run_groups(opt):
    w=opt.work.resolve()
    plan=freeze(w,opt.previous.resolve())
    if opt.plan_only:
        print(json.dumps([(g["key"],len(g["names"]),g["project_imports"]) for g in plan["groups"]]))
        return
    prefix=load(w/"runs/saved-first-3/evidence/result.json")
    assert set(prefix["targets"])==set(plan["first_three"]) and all(prefix["terminal_acceptance"].values())
    for group in plan["groups"]:
        key=group["key"]
        folder=w/"runs"/key
        out=folder/"evidence/result.json"
        if not out.exists():
            cmd=[sys.executable,"-B",str(w/"replay_branches.py"),"--family",key]
            for arg in ("work","previous","bin","lls","records"):cmd.extend(["--"+arg,str(getattr(opt,arg).resolve())])
            if (folder/"evidence/readback.json").is_file():
                cmd.append("--resume-readback")
                stream=folder/"branches.ndjson"
                if stream.exists() and not (folder/"evidence/export.json").is_file():
                    archive=folder/("branches.interrupted."+str(stream.stat().st_ino)+".ndjson")
                    if archive.exists():raise FileExistsError(archive)
                    stream.rename(archive)
            subprocess.run(cmd,check=True)
        rec=load(out)
        assert rec["provider"]==REV and rec["source_closure_modules"]==group["project_imports"]
        assert set(rec["targets"])==set(rec["stream"]["roots"])==set(group["names"])
        assert all(rec["terminal_acceptance"].values()) and set(rec["stream"]["axiom_declarations"])==STANDARD
        assert all(set(ax)==STANDARD for ax in rec["target_axioms"].values())
        assert sha(folder/"branches.ndjson")==rec["stream"]["sha256"]
        accepted={g["key"]:sha(w/"runs"/g["key"]/"evidence/result.json") for g in plan["groups"] if (w/"runs"/g["key"]/"evidence/result.json").exists() and all(load(w/"runs"/g["key"]/"evidence/result.json")["terminal_acceptance"].values())}
        write(w/"bounded-provider-progress.json",dict(plan_sha256=sha(w/"bounded-provider-plan.json"),
              prefix_result_sha256=sha(w/"runs/saved-first-3/evidence/result.json"),accepted_groups=accepted,
              checked_names=plan["first_three"]+[name for g in plan["groups"] if g["key"] in accepted for name in g["names"]],
              complete_joint_25_target_stream=False))
        if opt.stop_after==key:break


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("work","previous","bin","lls","records"):parser.add_argument("--"+name,type=Path,required=True)
    parser.add_argument("--plan-only",action="store_true")
    parser.add_argument("--stop-after")
    run_groups(parser.parse_args())
