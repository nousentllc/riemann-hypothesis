"""Recompute the scientific claims from the distributed W02 receipts."""
from collections import Counter
from hashlib import sha256
import gzip
import json
import math
from pathlib import Path
import re
import statistics
from provider_restore import FIRST, LEANTAR, MANIFEST, REV, load, sha

STANDARD={"propext","Classical.choice","Quot.sound"}

def check_selected(e,owners):
    results=load(e/"checkers/result.json");stream=results["stream"]
    assert len(stream["roots"])==25 and set(stream["axiom_declarations"])==STANDARD
    assert set(results["targets"])==set(owners["targets"]) and results["source_closure_modules"]==2795
    for name,r in stream["roots"].items():
        assert set(results["target_axioms"][name])==STANDARD and r["type_id"]>=0 and r["value_id"]>=0
        assert r["kind"]=={"theorem":"thm","definition":"def"}[owners["targets"][name]["kind"]]
    for k in ("readback","export","leanchecker","conron"):
        rc=load(e/"checkers"/(k+".json"))
        if k in results:assert rc==results[k]
        assert rc["exit"]==0 and rc["stderr_sha256"]==sha(e/"checkers"/(k+".stderr"))
        if k!="export":assert rc["log_sha256"]==sha(e/"checkers"/(k+".log"))
        else:assert (rc["stream_bytes"],rc["stream_sha256"])==(stream["bytes"],stream["sha256"])
    assert "Lean default kernel accepts the solution" in (e/"checkers/leanchecker.log").read_text()
    assert f"con-ron: accepted {results['verified_declarations']} declarations (--verified)" in (e/"checkers/conron.log").read_text()
    return results

def run(root,require_selected=True):
    e=root/"evidence"
    plan=load(e/"plan.json");stats=load(e/"storage-estimates.json");sample=load(e/"storage-sample.json")
    assert plan["provider"]==REV and plan["manifest_sha256"]==MANIFEST
    assert sha(e/"plan.json")==stats["plan_sha256"] and sha(e/"storage-sample.json")==stats["sample_sha256"]
    assert len(sample)==stats["matched"]==plan["sample_total"]==384
    assert {v["module"] for v in sample}=={m for s in plan["strata"] for m in s["modules"]}
    assert sum(s["population"] for s in plan["strata"])==plan["population"]==stats["population"]==149395
    archive_rows={}
    with gzip.open(e/"selected-archive-inventory.jsonl.gz","rt") as f:
        for r in map(json.loads,f):
            assert r["module"] not in archive_rows and re.fullmatch("[0-9a-f]{64}",r["archive_sha256"])
            assert sum(p["bytes"] for k,p in r["parts"].items() if k.startswith(".olean"))==r["lean_object_bytes"]
            archive_rows[r["module"]]=r
    for x in sample:
        row=archive_rows[x["module"]]
        assert (x["archive"],x["proof_objects"])==(row["archive_bytes"],row["lean_object_bytes"])
    for key,expect in stats["estimates"].items():
        total=variance=0
        for s in plan["strata"]:
            xs=[v[key] for v in sample if v["stratum"]==s["log2_source_bytes"]]
            N=s["population"]; n=s["draw"]; assert n==len(xs)
            total+=N*statistics.mean(xs)
            if n>1:variance+=(1-n/N)*N*N*statistics.variance(xs)/n
        assert (round(total),round(math.sqrt(variance)))==(expect["total_bytes"],expect["sampling_se_bytes"])
    owners=load(e/"owner-audit-500.json");cases=load(e/"branches-500.json")
    assert {r["name"] for r in cases}==set(owners["targets"])
    assert owners["leantar_sha256"]==LEANTAR and owners["cases_sha256"]==sha(e/"branches-500.json")
    kinds=Counter(v["kind"] for v in owners["targets"].values())
    assert kinds=={"theorem":23,"definition":2}
    paths=set()
    for r in cases:
        t=owners["targets"][r["name"]]
        edges=[(v["source"],v["target"]) for v in t["value_edges"]]
        assert edges==list(zip(r["value_path"],r["value_path"][1:])) and t["owner"]==r["owner"]
        paths.update(edges)
    assert len(paths)==54
    results=check_selected(e,owners) if require_selected else None
    if results is None:
        rc=load(e/"checkers/readback.json")
        assert rc["exit"]==0 and rc["log_sha256"]==sha(e/"checkers/readback.log")
        requested=dict(re.findall(r"^'(.+?)' depends on axioms:\s*\[([^\]]+)\]", (e/"checkers/readback.log").read_text(),re.M))
        assert set(requested)==set(owners["targets"])
        assert all({v.strip() for v in ax.split(",")}==STANDARD for ax in requested.values())
    original=load(e/"wrapper-original.json");first=archive_rows[FIRST]
    assert first["archive_sha256"]=="678c6c9ff7037c6c7092ab21ff3ab2ff33b145bc4a249defae662047e19da332"
    assert original["events"][0]["missing"]==FIRST
    probe_tags=["advance-online","representation-branch","source-order-prefix"]
    probe_tags.extend(tag for tag in ("semiabelian-extension","vanishing-frontier","join-compact") if (e/(tag+".json")).is_file())
    for tag in probe_tags:
        nxt=load(e/(tag+".json"))
        assert nxt["events"][0]["missing"]==original["events"][-1]["missing"]
        assert all(n in archive_rows for n in nxt["supplied_modules"])
        if tag=="semiabelian-extension":
            assert nxt["previous_result_sha256"]==sha(e/"source-order-prefix.json")
            assert nxt["bootstrap_modules"]==original["events"][-1]["supplied"]
            assert len(nxt["supplied_modules"])==nxt["bootstrap_modules"]+original["events"][-1]["additional"]
        if tag in ("vanishing-frontier","join-compact"):
            earlier="semiabelian-extension" if tag=="vanishing-frontier" else "vanishing-frontier"
            assert nxt["previous_result_sha256"]==sha(e/(earlier+".json"))
            assert nxt["bootstrap_modules"]==original["events"][-1]["supplied"]
            for before,after in zip(nxt["events"],nxt["events"][1:]):
                assert before["supplied"]+before["additional"]==after["supplied"]
        original=nxt
    last=original["events"][-1];assert last["exit"]!=0
    wrapper_comparison={}
    if (e/"wrapper-storage-comparison.json").is_file():
        trial=load(e/"wrapper-storage-comparison.json")
        assert trial["wrapper_sha256"]==original["wrapper_sha256"] and trial["provider"]==REV
        assert trial["previous_result_sha256"]==sha(e/"vanishing-frontier.json")
        assert trial["compact_install_sha256"]==sha(e/"compact-restore.json")
        assert trial["supplied"]==load(e/"vanishing-frontier.json")["events"][-1]["supplied"]+load(e/"compact-restore.json")["module_count"]
        assert set(trial["conditions"])=={"expanded","compact-repeat"}
        for label,condition in trial["conditions"].items():
            rc=condition["measurement"]
            assert rc["command"]==["lean","-j1","Unconditional/LLSUnconditional.lean"]
            wrapper_comparison[label]=dict(exit=rc["exit"],wall_seconds=rc["wall_seconds"],
                signal=condition.get("signal"),missing=condition.get("missing"))
            if "missing" in condition:
                assert condition["missing"] in condition["diagnostic"] and rc["exit"]!=0
                last=dict(supplied=trial["supplied"],exit=rc["exit"],missing=condition["missing"],
                          project_closure=condition["project_closure"],additional=condition["additional"],representation=label)
    if (e/"volume-expanded.json").is_file():
        continuation=load(e/"expanded-continuation.json")
        assert continuation["measured_comparison_sha256"]==sha(e/"wrapper-storage-comparison.json")
        run=load(e/"volume-expanded.json")
        assert run["previous_result_sha256"]==sha(e/"expanded-continuation.json")
        assert run["wrapper_sha256"]==continuation["wrapper_sha256"] and run["provider"]==REV
        assert run["bootstrap_modules"]==len(continuation["supplied_modules"])==last["supplied"]
        assert set(continuation["supplied_modules"])<=set(run["supplied_modules"])<=archive_rows.keys()
        first=run["events"][0]
        if "missing" in first:assert first["missing"]==last["missing"]
        for former,later in zip(run["events"],run["events"][1:]):
            assert former["supplied"]+former["additional"]==later["supplied"]
        terminal=run["events"][-1]
        assert terminal["supplied"]==len(run["supplied_modules"])
        if "missing" in terminal:last=terminal
        wrapper_comparison["expanded-continuation"]=terminal
    if (e/"compact-restore.json").is_file():
        compact=load(e/"compact-restore.json")
        inventory=e/"compact-file-inventory.jsonl.gz"
        assert compact["inventory_sha256"]==sha(inventory)
        paired=set()
        totals=Counter()
        with gzip.open(inventory,"rt") as data:
            for row in map(json.loads,data):
                module=row["module"]
                assert module not in paired and row["archive_sha256"]==archive_rows[module]["archive_sha256"]
                paired.add(module)
                by_file={f["file"]:f for f in row["files"]}
                assert len(by_file)==len(row["files"])
                for suffix,part in archive_rows[module]["parts"].items():
                    f=by_file["lib/"+module.split(".")[-1]+suffix]
                    assert (f["sha256"],f["bytes"])==(part["sha256"],part["bytes"])
                for f in row["files"]:
                    totals.update(matched_files=1,logical_bytes=f["bytes"],transparent_compressed_files=int(f["compressed"]),
                                  expanded_allocated_bytes=512*f["expanded_blocks_512"],installed_allocated_bytes=512*f["installed_blocks_512"])
        assert all(compact[k]==v for k,v in totals.items())
        assert len(paired)==compact["paired_modules"] and len(paired)+compact["reused_modules"]==compact["module_count"]
        assert compact["module_count"]==load(e/"vanishing-frontier.json")["events"][-1]["additional"]
        for row in load(e/"apfs-pilot-readback.json")["owners"].values():
            assert row["expanded"]["exit"]==row["compact"]["exit"]==0
            assert row["expanded"]["stdout_sha256"]==row["compact"]["stdout_sha256"]
    image=load(e/"image-control.json")
    assert image["all_payload_files_identical"] and image["project_modules"]==2620
    assert image["imports"]["image"]["exit"]==image["imports"]["expanded"]["exit"]==0
    assert load(e/"host.json")["mounted_sample_read_only"]
    rebuilt=load(e/"source-build-two.json")
    assert rebuilt["owner_audit_sha256"]==sha(e/"owner-audit-500.json")
    control=load(e/"source-build-control.json")
    for key,filename in (("source_root","source-build-two.json"),("repository_root","source-build-reporoot.json"),("divergence","source-build-two-differences.json")):
        assert control["receipt_sha256"][key]==sha(e/filename)
    for c in control["results"].values():
        assert c["repository_root"]["type_equal"] and c["repository_root"]["proof_equal"]
        assert c["repository_root"]["matching_part_count"]==3 and c["source_root"]["matching_part_count"]==0
    for file,logs in (("source-build-two.json","source-build-two-exact-logs.json"),("source-build-reporoot.json","source-build-reporoot-logs.json")):
        captures=load(e/logs)
        for index,r in enumerate(load(e/file)["results"].values(),1):
            for task,prefix in (("compiler","build"),("comparison","compare")):
                for out in ("stdout","stderr"):
                    assert sha256(captures[f"{prefix}-{index}.{out}"].encode()).hexdigest()==r[task][out+"_sha256"]
    fresh=load(e/"fresh-checkers/result.json")
    assert set(fresh["targets"])==set(rebuilt["results"])
    assert fresh["source_built_owner_parts"]=={v["module"]:v["rebuilt_parts"] for v in rebuilt["results"].values()}
    for name,v in rebuilt["results"].items():
        assert v["compiler"]["exit"]==0 and v["comparison"]["exit"]==0
        assert v["expressions"]["type_equal"] and v["expressions"]["same_universe_parameters"]
        assert not v["expressions"]["proof_alpha_equivalent"] and not any(v["identical_part"].values())
        assert owners["targets"][name]["kind"]=="theorem" and fresh["stream"]["roots"][name]["kind"]=="thm"
    assert set(fresh["stream"]["axiom_declarations"])==STANDARD and all(fresh["terminal_acceptance"].values())
    for k in ("readback","leanchecker","conron"):
        assert fresh[k]["exit"]==0 and fresh[k]["log_sha256"]==sha(e/"fresh-checkers"/(k+".log"))
    assert "Lean default kernel accepts the solution" in (e/"fresh-checkers/leanchecker.log").read_text()
    assert f"con-ron: accepted {fresh['verified_declarations']} declarations (--verified)" in (e/"fresh-checkers/conron.log").read_text()
    control_dir=e/"coverage-control"
    coverage=load(control_dir/"result.json")
    assert coverage["source_sha256"]==sha(root/"ExportCoverageControl.lean")
    assert coverage["tool_sha256"]==load(root.parent/"analytic/toolchain.json")["sha256"]
    if require_selected:assert coverage["tool_sha256"]==load(e/"postcheck-streams.json")["binaries"]
    complete_bytes=(control_dir/"complete.ndjson").read_bytes()
    one_root=(control_dir/"one-complete-root.ndjson").read_bytes()
    assert complete_bytes.startswith(one_root) and one_root.endswith(b"\n") and len(one_root)<len(complete_bytes)
    assert complete_bytes[:-5]==(control_dir/"incomplete-final-record.ndjson").read_bytes()
    for file,case in coverage["cases"].items():
        control_stream=control_dir/file
        assert case["sha256"]==sha(control_stream) and case["bytes"]==control_stream.stat().st_size
        for kernel,disposition in case["checkers"].items():
            stem=control_stream.stem+"-"+kernel
            measured=load(control_dir/(stem+".json"))
            assert measured["exit"]==disposition["exit"]
            for kind in ("log","stderr","time"):
                assert sha(control_dir/(stem+"."+kind))==measured[kind+"_sha256"]
    if results is not None and (e/"prefix-comparison.json").is_file():
        stream=results["stream"]
        comparison=load(e/"prefix-comparison.json")
        earlier=load(e/"interrupted-index.json")
        fixed=load(e/"paused-identity.json")
        assert fixed["provider"]==REV and fixed["compiled_harness_sha256"]==results["harness_olean_sha256"]
        assert earlier["sha256"]==comparison["preserved_sha256"]==fixed["streams"]["500"]["sha256"]
        assert earlier["bytes"]==comparison["preserved_bytes"]==fixed["streams"]["500"]["bytes"]
        assert set(earlier["complete_target_records"])|set(earlier["missing_names"])==set(results["targets"])
        assert earlier["missing_names"]==["UpperTheory.Lit.linnik"] and len(earlier["complete_target_records"])==24
        assert (comparison["final_sha256"],comparison["final_bytes"])==(stream["sha256"],stream["bytes"])
        assert comparison["preserved_bytes"]<=results["stream"]["bytes"]
        assert comparison["byte_identical_prefix"]==(comparison["new_prefix_sha256"]==comparison["preserved_sha256"])
    report=dict(provider=REV,source_modules=plan["population"],sample_modules=len(sample),
      measured_archive_count=len(archive_rows),selected_target_count=len(cases),target_kinds=dict(kinds),
      distinct_owner_modules=owners["distinct_target_owners"],directly_observed_value_edges=len(paths),
      source_rebuilt_owners=list(rebuilt["results"]),source_rebuilt_export_sha256=fresh["stream"]["sha256"],
      source_rebuilt_declarations=fresh["verified_declarations"],source_rebuilt_terminal_acceptance=fresh["terminal_acceptance"],
      byte_identical_repository_root_parts=sum(c["repository_root"]["matching_part_count"] for c in control["results"].values()),
      whole_provider="open",discharged_wrapper="open",final_wrapper_event=last,
      wrapper_storage_conditions=wrapper_comparison)

    if results is None:
        report.update(selected_leanchecker="no paired result claimed in this edition",
                      selected_conron="no paired result claimed in this edition")
    else:
        stream=results["stream"]
        report.update(selected_import_module_count=results["source_closure_modules"],stream_bytes=stream["bytes"],
                      stream_sha256=stream["sha256"],declarations=results["verified_declarations"],
                      axiom_declarations=sorted(STANDARD),selected_leanchecker="accepted",selected_conron="accepted")
    if (e/"bounded-provider-plan.json").is_file():
        from audit_bounded import verify
        report["bounded_replays"]=verify(root)
    return report

if __name__=="__main__":
    import argparse
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--root",type=Path,default=Path(__file__).resolve().parent)
    p.add_argument("--before-selected-verdict",action="store_true",help="Audit the explicitly scoped two-theorem and storage edition")
    args=p.parse_args()
    recorded=load(args.root/"result.json")
    partial=recorded["selected_leanchecker"]=="no paired result claimed in this edition"
    if args.before_selected_verdict and not partial:raise ValueError("Published edition claims a completed selected export")
    recomputed=run(args.root,require_selected=not partial)
    if recomputed!=recorded:raise ValueError("Recomputed claims differ from the distributed result")
    print(json.dumps(recomputed,indent=2))
