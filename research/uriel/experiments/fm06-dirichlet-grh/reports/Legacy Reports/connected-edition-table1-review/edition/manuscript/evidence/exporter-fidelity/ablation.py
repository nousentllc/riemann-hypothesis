"""Isolate each cache-key change on the joint demo and two Mathlib roots."""
from pathlib import Path
import hashlib,json,os,shutil,subprocess,sys
d=Path(__file__).resolve().parent
tool=Path(sys.argv[1]).resolve()
math=Path(sys.argv[2]).resolve()
env=dict(os.environ,PATH=str(tool)+':'+os.environ['PATH'])
stock=(tool.parent/'src/lean/LeanExport/Basic.lean').read_text()
patch=(d/'submission/project/PatchedExport/Basic.lean').read_text()
rows=[]
demo=d/'replay'; roots=['ExportOrder.'+n for n in ('addExplicit','addImplicit','reflX','reflY','idInst','idDefault')]
for case in ['visited','noMData']:
 proj=d/('variant-'+case)
 shutil.copytree(d/'submission/project',proj)
 source=stock
 for old,new in [('visitedExprs : HashMap Expr Nat','visitedExprs : HashMap ExprStructEq Nat'),('getIdx e "ie"','getIdx (e : ExprStructEq) "ie"')] if case=='visited' else [('noMDataExprs : HashMap Expr Expr','noMDataExprs : HashMap ExprStructEq Expr'),('noMDataExprs[e]?','noMDataExprs[(e : ExprStructEq)]?'),('noMDataExprs.insert e e\'',"noMDataExprs.insert (e : ExprStructEq) e'")]:
  assert source.count(old)==1 and new in patch
  source=source.replace(old,new)
 (proj/'PatchedExport/Basic.lean').write_text(source)
 subprocess.run([tool/'lake','build','patched-leanexport'],cwd=proj,env=env,check=True,stdout=subprocess.DEVNULL)
 for tag,mod,names,cwd in [('forward','Demo',roots,demo),('galois','Mathlib.Order.GaloisConnection.Defs',['GaloisConnection.le_iff_le'],math),('prime','Mathlib.Data.Nat.Prime.Defs',['Nat.Prime.two_le'],math)]:
  stream=d/'results'/f'{case}_only_{tag}.ndjson'
  with stream.open('wb') as out:
   subprocess.run([tool/'lake','env',proj/'.lake/build/bin/patched-leanexport',mod,'--',*names],cwd=cwd,env=env,check=True,stdout=out)
  out=subprocess.run([tool/'lake','env',demo/'.lake/build/bin/roundtrip',mod,stream],cwd=cwd,env=env,capture_output=True,text=True)
  (d/'results'/f'{case}_only_{tag}.roundtrip.tsv').write_text(out.stdout)
  lines=out.stdout.splitlines();assert lines[-1].startswith('SUMMARY\t') and all(l.endswith('eqv=true\tequal=false') for l in lines[:-1])
  summary=dict(x.split('=') for x in lines[-1].split('\t')[1:])
  assert int(summary['structurally_different_fields'])==len(lines)-1 and out.returncode==int(len(lines)>1)
  verdicts=[]
  for cmd,token in [([tool/'leanchecker','--from-export',stream],'accepts'),([tool/'con-ron','--verified','--jobs=1',stream],'accepted')]:
   p=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,check=True)
   assert token in p.stdout
   verdicts.append(p.stdout.strip())
  rows.append(dict(structural_key=case,root=tag,sha256=hashlib.sha256(stream.read_bytes()).hexdigest(),bytes=stream.stat().st_size,summary=summary,checkers=verdicts))
  print(case,tag,summary,flush=True)
(d/'results/ablation.json').write_text(json.dumps(rows,indent=2)+'\n')
