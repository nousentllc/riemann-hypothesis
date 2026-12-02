"""Check group boundaries, source identity, target coverage and both terminal receipts."""
import json
from pathlib import Path
import re
from provider_restore import REV, load, sha

STANDARD={"Classical.choice","Quot.sound","propext"}


def verify(root):
    e=root/"evidence"
    plan=load(e/"bounded-provider-plan.json")
    assert plan["provider"]==REV and plan["source_sha256"]==sha(e/"branches-500.json")
    owners=load(e/"owner-audit-500.json")["targets"]
    names=plan["first_three"]+[n for g in plan["groups"] for n in g["names"]]
    assert len(set(names))==len(names)==25 and set(names)==set(owners)
    assert all(g["project_imports"]<=plan["max_project_imports"] and len(g["names"])<=plan["max_group_roots"] for g in plan["groups"])
    audited={}
    for label,requested in [("saved-first-3",plan["first_three"])]+[(g["key"],g["names"]) for g in plan["groups"]]:
        d=e/"bounded"/label
        if not (d/"result.json").is_file():continue
        rec=load(d/"result.json")
        assert rec["targets"]==requested and set(rec["stream"]["roots"])==set(requested)
        assert set(rec["stream"]["axiom_declarations"])==STANDARD
        if label=="saved-first-3":
            prior=load(e/"interrupted-index.json")
            assert rec["source_sha256"]==prior["sha256"] and rec["first_byte"]==0
            assert rec["tool_sha256"]==load(root.parent/"analytic/toolchain.json")["sha256"]
            assert rec["readback_sha256"]==sha(e/"checkers/readback.log")
            bounds=[prior["complete_target_records"][n]["byte_end_exclusive"] for n in requested]
            assert max(bounds)==rec["exclusive_end"]==rec["stream"]["bytes"]
        else:
            assert rec["provider"]==REV and rec["stream"]==load(d/"stream-audit.json")
            assert all(set(a)==STANDARD for a in rec["target_axioms"].values())
        for name,row in rec["stream"]["roots"].items():
            assert row["kind"]=={"theorem":"thm","definition":"def"}[owners[name]["kind"]]
            assert row["value_id"]>=0 and row["type_id"]>=0
        dispositions={}
        for k in ("leanchecker","conron"):
            rc=load(d/(k+".json"))
            assert rc==rec[k] and rc["log_sha256"]==sha(d/(k+".log")) and rc["stderr_sha256"]==sha(d/(k+".stderr"))
            assert rc["time_sha256"]==sha(d/(k+".time"))
            if label!="saved-first-3":assert rc["stream_sha256"]==rec["stream"]["sha256"]
            log=(d/(k+".log")).read_text()
            marker="Lean default kernel accepts the solution" if k=="leanchecker" else r"con-ron: accepted \d+ declarations \(--verified\)"
            dispositions[k]=rc["exit"]==0 and bool(re.search(marker,log))
        assert dispositions==rec["terminal_acceptance"]
        if all(dispositions.values()):
            for name in requested:
                if name in audited:raise ValueError("Overlapping planned groups")
                audited[name]=label
    return dict(requested_roots=25,paired_root_count=len(audited),paired_roots=audited,
                remaining_roots=[n for n in names if n not in audited],single_joint_export_accepted=False)

if __name__=="__main__":
    print(json.dumps(verify(Path(__file__).resolve().parent),indent=2))
