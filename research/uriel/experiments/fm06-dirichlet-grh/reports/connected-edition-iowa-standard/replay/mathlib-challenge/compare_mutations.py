"""Change precisely one root coefficient or the Bach domain, and compare the exact statement projections."""
import subprocess
from challenge_env import BIN,ENV,HERE,AXIOMS,PRIMITIVES
from run_comparison_stages import compare

def run():
    header=(HERE/'BoundStatements.lean').read_text()
    targets=(HERE/'ClosedChallenge.lean').read_text().split('\n',1)[1]
    orig=header+targets
    for mod,token,new,who,level in [
        ('BachHalf','theorem bach : Ankeny.BachSubgroupBound 2','theorem bach : Ankeny.BachSubgroupBound (1/2)','FM06.ProviderReplay.bach','theorem'),
        ('MillerHalf','theorem miller : Miller.MillerStatement 2','theorem miller : Miller.MillerStatement (1/2)','FM06.ProviderReplay.miller','theorem'),
        ('MillerQuarter','theorem miller : Miller.MillerStatement 2','theorem miller : Miller.MillerStatement (1/4)','FM06.ProviderReplay.miller','theorem'),
        ('BachWithoutProper','H ≠ ⊤ →','', 'Ankeny.BachSubgroupBound','definition')
    ]:
        if orig.count(token)!=1:raise ValueError(token)
        (HERE/(mod+'.lean')).write_text(orig.replace(token,new))
        subprocess.run([BIN/'lean','-j1','-o',mod+'.olean',mod+'.lean'],cwd=HERE,env=ENV,check=True)
        stream=HERE/(mod+'.ndjson')
        with stream.open('wb') as out:
            subprocess.run([BIN/'leanexport',mod,'--','FM06.ProviderReplay.bach','FM06.ProviderReplay.miller',
                            'Quot','Quot.mk','Quot.lift','Quot.ind',*AXIOMS,*PRIMITIVES],cwd=HERE,env=ENV,stdout=out,check=True)
        # The comparison implementation emits distinct definition and theorem diagnostics.
        if level=='theorem':
            expected=f"Challenge and solution theorem statement do not match: '{who}'"
        else:
            import json
            expected=json.loads((HERE/'ChangedBachDomain.json').read_text())['expected_rejection']
        compare(mod,stream,HERE/'closed-statement-records.ndjson','FM06.ProviderReplay',expected)

if __name__=='__main__':run()
