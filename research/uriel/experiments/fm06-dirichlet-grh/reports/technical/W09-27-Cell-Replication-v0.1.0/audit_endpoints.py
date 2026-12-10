"""Audit the exact generated endpoint target inventory and terminal Lean log."""
import hashlib,json,re,sys
from pathlib import Path

def require(ok,msg):
    if not ok:raise ValueError(msg)

def verify(text,roots):
    require(len(roots)==len(set(roots))==30,'30 unique endpoint roots')
    require(not re.search(r'(?im)(?:^|[\s:])(?:error|warning)(?:\[[^\]\r\n]*\])?\s*:|\bsorryAx\b',text),'Lean diagnostics or sorryAx')
    allowed={'propext','Classical.choice','Quot.sound'};result={}
    for key in roots:
        matches=re.findall(r"'"+re.escape(key)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",text)
        require(len(matches)==1,'missing or duplicate target '+key)
        axioms={v.strip() for v in matches[0].split(',') if v.strip()}
        require(axioms<=allowed,'unexpected axioms '+key)
        result[key]=sorted(axioms)
    return result

def main():
    p=Path(sys.argv[1]);roots=(p/'targets.txt').read_text().splitlines()
    result=verify((p/'kernel.log').read_text(),roots)
    for name in ('W09Elementary.olean','W09TwentySevenEndpoints.olean'):
        require((p/name).is_file() and (p/name).stat().st_size>0,'missing compiled file '+name)
    print(json.dumps(dict(status='PASS',roots=result,scope='Elementary logarithm overlap, strict cutoff floors and interval coverage for the 27-cell alternative. Analytic exclusions remain open.',
                         source_sha256=hashlib.sha256((p/'W09TwentySevenEndpoints.lean').read_bytes()).hexdigest()),indent=2))

if __name__=='__main__':main()
