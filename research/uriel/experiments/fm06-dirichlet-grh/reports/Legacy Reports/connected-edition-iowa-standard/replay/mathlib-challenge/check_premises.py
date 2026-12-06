"""Check that restoring the Dirichlet premise at either closed root independently triggers a mismatch."""
import subprocess
from challenge_env import HERE,BIN,ENV,AXIOMS,PRIMITIVES
from run_comparison_stages import compare

def run():
    front=(HERE/"ConditionalChallenge.lean").read_text().split("namespace FM06.FinalFinite")[0]
    raw=(HERE/"ClosedChallenge.lean").read_text().split("namespace FM06.ProviderReplay")[1]
    closed=HERE/"closed-statement-records.ndjson"
    for leaf in ("bach","miller"):
        module="Restored"+leaf.capitalize()+"Premise"
        token="theorem "+leaf+" :"
        if raw.count(token)!=1:raise ValueError(token)
        source=front+"namespace FM06.ProviderReplay"+raw.replace(token,"theorem "+leaf+" (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) :")
        (HERE/(module+".lean")).write_text(source)
        cmd=[BIN/"lean","-j1","-o",module+".olean",module+".lean"]
        subprocess.run(cmd,cwd=HERE,env=ENV,check=True)
        stream=HERE/(module+".ndjson")
        with stream.open("wb") as out:
            subprocess.run([BIN/"leanexport",module,"--","FM06.ProviderReplay.bach","FM06.ProviderReplay.miller",
                            "Quot","Quot.mk","Quot.lift","Quot.ind",*AXIOMS,*PRIMITIVES],cwd=HERE,env=ENV,stdout=out,check=True)
        rejection="Challenge and solution theorem statement do not match: 'FM06.ProviderReplay."+leaf+"'"
        compare(module,stream,closed,"FM06.ProviderReplay",rejection)
if __name__=="__main__":run()
