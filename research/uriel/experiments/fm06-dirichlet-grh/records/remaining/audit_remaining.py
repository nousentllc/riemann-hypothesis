"""Audit the schedules, declared assumptions and both recorded checker verdicts."""
import argparse
from collections import Counter
from hashlib import file_digest
import json
from pathlib import Path
import re

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
INTERVALS = {i:(2**(i+16), 2**(i+17)) for i in range(1,4)}
COUNTS = {1:(713,650,670,5), 2:(712,637,647,8), 3:(711,658,673,3)}
NATIVE = {f"LLS.chunk2_ok_{c}._native.native_decide.ax_1_1" for c in (1,2,3)}
CONSUMER_SUPPORT = [
    "FM06.Chunk0.chunk0_checked", "FM06.Chunk0.compact_iff_tail32803",
    "FM06.Chunk0.Alternate.chunk0_iff_tail1024",
    *(f"FM06.Lower.C{i}.closed" for i in range(1,11)),
    "FM06.C11.chunk11", "W03Uniform.Chunk12.chunk12_ok", "FM06.C13.chunk13",
    "FM06.Dyadic.whole",
]


def digest(path):
    with path.open("rb") as source:
        return file_digest(source,"sha256").hexdigest()


def read(path):
    return json.loads(path.read_text())


def receipt(directory, key):
    row, log = read(directory/f"{key}.json"), (directory/f"{key}.log").read_text()
    assert digest(directory/f"{key}.log")==row["log_sha256"] and row["exit"]==0, (directory,key)
    return row, log


def audit_pair(directory, result, roots, supporting=()):
    export,_ = receipt(directory,"export")
    lean, llog = receipt(directory,"leanchecker")
    ron, rlog = receipt(directory,"conron")
    assert lean["command"][1]=="--from-export" and ron["command"][1]=="--verified"
    assert lean["command"][-1]==ron["command"][-1] and "kernel accepts" in llog
    found=re.search(r"^con-ron: accepted (\d+) declarations \(--verified\)$",rlog,re.M)
    assert found and int(found[1])==result["declarations"] and "check done:" in rlog
    assert set(export["command"][3:])==set(roots)
    auto=read(directory/"stream-audit.json") if (directory/"stream-audit.json").is_file() else result
    assert set(auto["axiom_declarations"])==STANDARD
    assert set(auto["roots"])==set(roots)|set(supporting)
    assert all(t["type_id"]>0 and t["proof_id"]>0 for t in auto["roots"].values())
    assert auto["sha256"]==result["sha256"]==export["stream_sha256"]
    assert auto["bytes"]==result["bytes"]==export["stream_bytes"]
    assert result["lean"]==lean["wall_seconds"] and result["conron"]==ron["wall_seconds"]
    return {k:result[k] for k in ("bytes","sha256","lean","conron","declarations")}


def field(root, chunk):
    survey = root/"inputs"/f"survey{chunk}.json"
    seed = root/"inputs"/f"seeds{chunk}.json"
    directory = root/f"chunk{chunk}"
    gen = read(directory/"generation.json")
    assert digest(survey)==gen["inputs"][survey.name] and digest(seed)==gen["inputs"][seed.name]
    for name,want in gen["generated_sha256"].items():
        assert digest(directory/name)==want, (chunk, name)
    families = read(survey)
    a,b=INTERVALS[chunk]
    cursor=a
    rows=[row for family in families for row in family["rows"]]
    for row in rows:
        assert (row["a"],row["b"])==(cursor,min(b,cursor+max(1,cursor>>10)))
        cursor=row["b"]
    assert cursor==b
    hits={(r["q"],f["x"]):r for f in families for r in f["hits"]}
    pointwise=sum(h["cost"]>=h["row_budget"] for h in hits.values())
    assert {(item["q"], item["x"]) for item in read(seed)}==hits.keys()
    witnesses=[row for p in directory.glob("RemainingLift*.json") for row in read(p)]
    assert len(witnesses)==len(hits) and {(w["q"],w["x"]) for w in witnesses}==hits.keys()
    methods=Counter(s["method"] for w in witnesses for s in w["stages"])
    assert methods==gen["methods"]
    assert (len(rows),pointwise,len(hits),methods["prior-order"])==COUNTS[chunk]
    info=dict(interval=[a,b], blocks=len(rows), raw=sum(len(f["hits"]) for f in families),
              pointwise=pointwise, shared=len(hits), methods=dict(methods), families=len(families))
    evidence = root/"evidence"/f"chunk{chunk}"
    label=f"FM06.Lower.C{chunk}"
    _, log=receipt(evidence,f"LowerClosed{chunk}")
    assert f"checkChunk 1024 10 {a} {b} = true" in log
    assert all(f"'{label}.{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]" in log
               for theorem in ("closed","sound","all_blocks"))
    assert f"'{label}.row_count' does not depend on any axioms" in log
    result=read(evidence/"result.json")
    roots=[f"{label}.{n}" for n in ("closed","sound","all_blocks","row_count")]
    assert set(result["supporting_proofs"])==set(gen["reused_frontier_proofs"])
    return dict(**info,**audit_pair(evidence,result,roots,gen["reused_frontier_proofs"]))


def audit(root):
    fields={str(i):field(root,i) for i in range(1,4)}
    control=root/"evidence/half-order"
    half=read(control/"result.json")
    inputs=read(root/"half-order"/"half-order-test-inputs.json")
    assert Counter(in_["chunk"] for in_ in inputs)=={1:7,2:10,3:1}
    roots=[f"FM06.RemainingEven.reaches_Q{i['q']}_N{i['n']}" for i in inputs]
    auxiliary=audit_pair(control,half,roots)
    consumer=root/"evidence/consumers"
    delta=read(consumer/"axiom-delta.json")
    allowed=lambda p:set(p)==STANDARD
    assert set(delta)=={"bach","miller","finite"}
    assert all(set(r["before"])==STANDARD|NATIVE and allowed(r["after"]) and set(r["removed"])==NATIVE
               for r in delta.values())
    _, log=receipt(consumer,"RemainingConsumers")
    assert log.count("hGRH : Erdos985.DirichletLNonvanishingRightOfHalf")==2
    assert "Ankeny.BachSubgroupBound 2" in log and "Miller.MillerStatement 2" in log
    sources=root/"consumers"
    changes=read(sources/"source-delta.json")
    original=root.parent/"chunk0/Chunk0Consumers.lean"
    replaced=sources/"RemainingConsumers.lean"
    assert (digest(original),digest(replaced))==(changes["base_sha256"],changes["source_sha256"])
    assert [r["chunk"] for r in changes["finite_branch_substitutions"]]==[1,2,3]
    assert changes["unchanged_local_declarations"]==["bach","miller"]
    before_source, after_source=original.read_text(),replaced.read_text()
    for r in changes["finite_branch_substitutions"]:
        assert before_source.count(r["before"])==after_source.count(r["after"])==1
        assert r["before"] not in after_source
    upstream=read(root/"evidence/regression/upstream-source-audit.json")
    baseline=root.parent/"baseline/evidence"
    manifest=baseline/"verified-source-files.json"
    assert upstream["prior_blob_manifest_sha256"]==digest(manifest)
    assert upstream["prior_blob_manifest_records_verified"]==len(read(manifest))==198
    upstream_pins=upstream["artifacts"]
    acquisitions={r["name"]:r for r in read(baseline/"acquisition.json")}
    assert set(upstream_pins)==set(acquisitions)|{"LLS"}
    assert upstream_pins["LLS"]["commit"]==read(root/"frontier/input-pins.json")["LLS_commit"]
    for name, prior in acquisitions.items():
        actual=upstream_pins[name]
        assert (actual["commit"],actual["archive_sha256"],actual["archive_bytes"])==(
            prior["commit"],prior["sha256"],prior["bytes"])
    assert sum(x["verified_archived_files"] for x in upstream_pins.values())==9847
    pending=not (consumer/"result.json").is_file()
    report = dict(remaining_fields=fields, local_alternative=auxiliary,
                  consumer_axioms=delta, consumer_replay="pending" if pending else "accepted",
                  dependency_sources=upstream)
    if (consumer/"conron.json").is_file():
        cr, transcript=receipt(consumer,"conron")
        bound=read(consumer/"stream-audit.json")
        accepted=re.search(r"^con-ron: accepted (\d+) declarations \(--verified\)$",transcript,re.M)
        assert accepted and cr["command"][:2]==["con-ron","--verified"]
        assert cr["stream_sha256"]==bound["sha256"]==read(consumer/"export.json")["stream_sha256"]
        assert set(bound["axiom_declarations"])==STANDARD
        report["consumer_conron_verdict"]=dict(declarations=int(accepted[1]),wall_seconds=cr["wall_seconds"],
                                               bytes=bound["bytes"],sha256=bound["sha256"])
        if pending:
            report["consumer_replay"]="con-ron accepted; leanchecker pending"
    if not pending:
        data=read(consumer/"result.json")
        report["consumer_stream"]=audit_pair(
            consumer,data,[f"FM06.FinalFinite.{n}" for n in ("bach","miller","finite")],
            CONSUMER_SUPPORT,
        )
        baseline = root.parent / "baseline/evidence/proof-exports.json"
        if baseline.is_file():
            original, = [r for r in read(baseline) if r["target"] == "LLS conditional finals"]
            assert original["leanchecker"] == "passed" and original["con_ron"] == "Declined: native axiom"
            report["stream_size_comparison"] = dict(original_sha256=original["sha256"],
                original_bytes=original["bytes"], joined_bytes=data["bytes"],
                additional_bytes=data["bytes"]-original["bytes"])
    interrupted=root/"evidence/interrupted-combined"
    if interrupted.exists():
        snap=read(interrupted/"interruption.json")
        assert all(digest(interrupted/key)==value for key,value in snap["log_sha256"].items())
        assert snap["stream_sha256"]==read(consumer/"export.json")["stream_sha256"]
        pattern=(rf"^con-ron: check {snap['last_reported_record']}/{snap['total_records_announced']} "
                 r"(.+) t=([\d.]+)s$")
        old=re.search(pattern,(interrupted/"conron.log").read_text(),re.M)
        assert old and float(old[2])==snap["checker_reported_elapsed_s"]
        if (consumer/"conron.json").is_file():
            _, conlog=receipt(consumer,"conron")
            new=re.search(pattern,conlog,re.M)
            if new and new[1]==old[1]:
                report["common_progress_record"]=dict(record=snap["last_reported_record"],declaration=old[1],
                        concurrent_seconds=float(old[2]),sequential_seconds=float(new[2]),stream_sha256=snap["stream_sha256"])
    interface=root/"provider-interface"
    resource=consumer/"resources"
    if (resource/"result.json").is_file():
        import sys
        sys.path.insert(0,str(resource))
        from summarize_checker_usage import summary
        measured=summary(resource,consumer)
        assert measured==read(resource/"result.json")
        assert set(measured["checkers"])==({"con-ron"} if pending else {"con-ron","leanchecker"})
        report["joined_resources"]=measured["checkers"]
    if interface.is_dir():
        import sys
        sys.path.insert(0,str(interface))
        from audit_provider import audit as audit_provider
        report["provider_interface"]=audit_provider(interface)
    return report


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("record",type=Path,nargs="?",default=Path(__file__).resolve().parent)
    print(json.dumps(audit(p.parse_args().record),indent=2))
