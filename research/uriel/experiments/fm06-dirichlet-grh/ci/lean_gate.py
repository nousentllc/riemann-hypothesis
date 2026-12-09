#!/usr/bin/env python3
"""Build pinned W06 candidates and audit the five exact declaration roots."""
import argparse, hashlib, json, os, re, subprocess, sys
from pathlib import Path
MATHLIB='56a005855ea17e0b0958f73ec801ae140b0a1679'
CHECKPOINT='107a1194d4f48458a66340935fb889d03b13ab09'
TOOLCHAIN='leanprover/lean4:v4.35.0'
TARGETS=['FM06.Obstruction.'+x for x in ['primeOrder_annihilator_iff','fails_iff_primeOrder','cost_product_dvd_iff','cost_iff_trivial_on_eligible','fails_iff_primitiveCost']]
ALLOW={'propext','Classical.choice','Quot.sound'}
def need(ok,msg):
    if not ok: raise ValueError(msg)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def parse(text):
    result={}
    for t in TARGETS:
        p=re.escape(t)
        matches=re.findall(r"'"+p+r"' depends on axioms:\s*\[([^\]]*)\]",text)
        none=re.findall(r"'"+p+r"' does not depend on any axioms",text)
        need(len(matches)+len(none)==1,'missing or duplicate axiom report '+t)
        axs={x.strip() for x in matches[0].split(',') if x.strip()} if matches else set()
        need(axs<=ALLOW,'unapproved axioms '+t+': '+str(sorted(axs-ALLOW)))
        result[t]=sorted(axs)
    need(len(re.findall(r"(?m)^'[^']+' (?:depends on axioms:|does not depend on any axioms)",text))==len(TARGETS),'unexpected axiom reports')
    return result
def test():
    good='\n'.join("'"+t+"' depends on axioms: [propext, Classical.choice, Quot.sound]" for t in TARGETS)
    need(len(parse(good))==5,'parser control')
    for s in [good.replace('Quot.sound','sorryAx',1),good.replace('propext','Lean.ofReduceBool',1),good.split('\n',1)[1],good+'\n'+good.split('\n')[0]]:
        try: parse(s)
        except ValueError: pass
        else: raise AssertionError('accepted bad axiom report')
    need(len(parse('\n'.join("'"+t+"' does not depend on any axioms" for t in TARGETS)))==5,'axiom-free control')
    print('PASS: axiom parser positive and rejection controls (synthetic text only).')
def run(cmd,cwd,out):
    with out.open('w') as f: r=subprocess.run(cmd,cwd=cwd,stdout=f,stderr=subprocess.STDOUT)
    print(out.read_text()[-6000:],flush=True)
    need(r.returncode==0,str(out)+': exit '+str(r.returncode))
def main(root,out):
    test(); out.mkdir(parents=True,exist_ok=True); project=root/'lean'
    need((project/'lean-toolchain').read_text().strip()==TOOLCHAIN,'toolchain pin')
    need(MATHLIB in (project/'lakefile.lean').read_text(),'mathlib pin')
    sources=sorted((project/'FM06').glob('*.lean'))
    need({p.name for p in sources}=={'PrimeOrder.lean','InverseObstruction.lean'},'candidate source inventory')
    for p in sources:
        body=re.sub(r'/-.*?-/', '',p.read_text(),flags=re.S)
        body=re.sub(r'--[^\n]*','',body)
        need(not re.search(r'\b(?:sorry|admit|native_decide|axiom|run_tac)\b',body),'disallowed proof escape in '+str(p))
    status={'checkpoint':CHECKPOINT,'workflow_commit':os.getenv('GITHUB_SHA','local'),'run_id':os.getenv('GITHUB_RUN_ID','local'),'attempt':os.getenv('GITHUB_RUN_ATTEMPT','1'),'toolchain':TOOLCHAIN,'mathlib':MATHLIB,'source_sha256':{p.name:sha(p) for p in sources},'kernel_checked_targets':0,'status':'NOT ACCEPTED: check logs'}
    def save(): (out/'verdict.json').write_text(json.dumps(status,indent=2,sort_keys=True)+'\n')
    save()
    run(['lean','--version'],project,out/'lean-version.log')
    need(re.search(r'\bversion 4\.35\.0(?:,|\s|\()', (out/'lean-version.log').read_text()),'Lean version mismatch')
    run(['lake','update'],project,out/'lake-update.log')
    mf=project/'lake-manifest.json'; data=json.loads(mf.read_text()); (out/'lake-manifest.json').write_bytes(mf.read_bytes())
    packages=project/data.get('packagesDir','.lake/packages')
    pins={}
    for q in data['packages']:
        if q['type']=='git':
            name=q['name']; need(re.fullmatch(r'[A-Za-z0-9_.-]+',name),'package name')
            actual=subprocess.check_output(['git','-C',str(packages/name),'rev-parse','HEAD'],text=True).strip()
            need(actual==q['rev'],'dependency revision mismatch '+name); pins[name]=actual
    need(pins.get('mathlib')==MATHLIB,'mathlib revision mismatch')
    need((packages/'mathlib'/'lean-toolchain').read_text().strip()==TOOLCHAIN,'mathlib toolchain mismatch')
    status['resolved_dependencies']=pins; save()
    run(['lake','exe','cache','get'],project,out/'cache.log')
    run(['lake','build','FM06'],project,out/'build.log')
    audit=project/'Audit.lean'; audit.write_text('import FM06.InverseObstruction\nset_option warningAsError true\n'+''.join('#print axioms '+t+'\n' for t in TARGETS))
    (out/'Audit.lean').write_bytes(audit.read_bytes())
    run(['lake','env','lean','Audit.lean'],project,out/'axioms.log')
    axioms=parse((out/'axioms.log').read_text())
    status.update(status='PASS: all five pinned candidate declarations compiled and transitive axioms audited',kernel_checked_targets=len(axioms),axioms=axioms,scope='Stock Lean build only; no independent proof-export replay, conductor shape formalization, endpoint certificates, or computation-to-envelope bridge.')
    save(); print(json.dumps(status,indent=2))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--selftest',action='store_true'); p.add_argument('--root',type=Path); p.add_argument('--out',type=Path); a=p.parse_args()
    if a.selftest: test()
    else: main(a.root.resolve(),a.out.resolve())
