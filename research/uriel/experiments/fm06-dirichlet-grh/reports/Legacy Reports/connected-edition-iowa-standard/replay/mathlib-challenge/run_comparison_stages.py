"""Report raw statement comparisons. A projected environment is never sent to a proof checker."""
import json
import subprocess
import time
from challenge_env import BIN,HERE,ENV,digest,PRIMITIVES,AXIOMS

def compare(label, challenge, solution, namespace, rejection=None):
    out=HERE/(label+".log")
    start=time.monotonic()
    cmd=[BIN/"lean","-j1","--run","CheckScope.lean",challenge.name,solution.name,namespace]
    with out.open("w") as log: status=subprocess.call(cmd,cwd=HERE,env=ENV,stdout=log,stderr=subprocess.STDOUT)
    text=out.read_text()
    expected=(status==0 and "Lake.Check.compareAt accepted both" in text) if rejection is None else (status==1 and rejection in text)
    receipt=dict(command=[cmd[0].name,*cmd[1:]],exit=status,meets_expectation=expected,expected_rejection=rejection,
                 challenge_sha256=digest(challenge),solution_view_sha256=digest(solution),log_sha256=digest(out),
                 comparator_source_sha256=digest(BIN.parent/"src/lean/lake/Lake/Check/Compare.lean"),
                 driver_sha256=digest(HERE/"CheckScope.lean"),wall_seconds=time.monotonic()-start)
    (HERE/(label+".json")).write_text(json.dumps(receipt,indent=2)+"\n")
    print(text,flush=True)
    if not expected:raise ValueError(label)

def controls(semantic=False):
    canonical=(HERE/"BoundStatements.lean").read_text()
    roots=(HERE/"ClosedChallenge.lean").read_text().split("\n",1)[1]
    mutations=[
        ("ChangedBach","≤ c * Real.log q ^ 2","< c * Real.log q ^ 2","Ankeny.BachSubgroupBound"),
        ("ChangedMiller","∃ r < s,","∃ r ≤ s,","Miller.IsStrongProbablePrime")]
    if semantic:
        mutations=[
            ("ChangedBachDomain","∃ a : (ZMod q)ˣ, a ∉ H ∧ ((a : ZMod q).val : ℝ)",
             "∃ a : ZMod q, 0 < a.val ∧ (∀ u : (ZMod q)ˣ, u ∈ H → (u : ZMod q) ≠ a) ∧ (a.val : ℝ)",
             "Ankeny.BachSubgroupBound"),
            ("ChangedMillerDrop","∃ r < s,","∃ r, r + 1 < s ∧","Miller.IsStrongProbablePrime")]
    for name,old,new,reject in mutations:
        if canonical.count(old)!=1:raise ValueError(old)
        (HERE/(name+".lean")).write_text(canonical.replace(old,new)+roots)
        subprocess.run([BIN/"lean","-j1","-o",name+".olean",name+".lean"],env=ENV,cwd=HERE,check=True)
        stream=HERE/(name+".ndjson")
        with stream.open("wb") as out:
            subprocess.run([BIN/"leanexport",name,"--","FM06.ProviderReplay.bach","FM06.ProviderReplay.miller",
                "Quot","Quot.mk","Quot.lift","Quot.ind",*AXIOMS,*PRIMITIVES],cwd=HERE,env=ENV,stdout=out,check=True)
        yield name,stream,reject

if __name__=="__main__":
    import sys
    if sys.argv[1:]==["--self-test"]:
        compare("selector-self-test",HERE/"ClosedChallenge.ndjson",HERE/"self-scope.ndjson","FM06.ProviderReplay")
    elif sys.argv[1:] in (["--controls"],["--semantic-controls"]):
        for name,stream,reject in controls(sys.argv[1:]==["--semantic-controls"]):compare(name,stream,HERE/"closed-statement-records.ndjson","FM06.ProviderReplay",reject)
    elif sys.argv[1:]==["--closed"]:
        import json
        full=json.loads((HERE/"closed-selection.json").read_text())
        if digest(HERE/"closed-scope.ndjson")!=full["projected_sha256"]:raise ValueError("Changed projection")
        minimal=json.loads((HERE/"minimized-scope.json").read_text())
        if minimal["original_selection_sha256"]!=full["projected_sha256"] or digest(HERE/"closed-statement-records.ndjson")!=minimal["sha256"]:
            raise ValueError("Changed minimized record set")
        compare("closed-statement-comparison",HERE/"ClosedChallenge.ndjson",HERE/"closed-statement-records.ndjson","FM06.ProviderReplay")
    else:raise SystemExit("Choose --self-test, --closed or --controls")
