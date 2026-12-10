#!/usr/bin/env python3
"""Audit only the three elementary negative-shift support roots."""
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys

ROOTS = tuple('FM06.W09.NegativeShift.' + n for n in
              ('zeroGeometry', 'gammaGeometry', 'pairDomination'))


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    out, accepted = map(Path, sys.argv[1:3])
    require(json.loads((accepted/'analytic-recovery.json').read_text())['status']=='PASS',
            'accepted analytic recovery')
    spec = importlib.util.spec_from_file_location('accepted_auditor', accepted/'analytic/audit.py')
    verifier = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verifier)
    require((out/'targets.txt').read_text().splitlines()==list(ROOTS), 'exact targets')
    sources = {n:out/(n+'.lean') for n in ('W09NegativeShiftEstimates','W09NegativeShiftAudit')}
    combined = '\n'.join(p.read_text() for p in sources.values())
    require(re.findall(r'(?m)^import\s+([\w.]+)\s*$', combined)==
            ['LLS.Analytic.Log.Identity','W09NegativeShiftEstimates'], 'exact imports')
    verifier.verify_source(combined, ROOTS)
    roots = verifier.verify_log((out/'kernel.log').read_text(), ROOTS)
    objects = {}
    for name, source in sources.items():
        obj = out/(name+'.olean')
        require(obj.is_file() and obj.stat().st_size>0, 'compiled object '+name)
        resource = (out/(name+'-resource.log')).read_text()
        def field(label):
            values=re.findall(r'(?m)^\s*'+re.escape(label)+r':\s*(.+)$',resource)
            require(len(values)==1, 'resource '+label)
            return values[0].strip()
        require(field('Exit status')=='0','compiler success')
        objects[name]={'source_sha256':digest(source),'olean_sha256':digest(obj),
            'olean_bytes':obj.stat().st_size,'wall_time':field('Elapsed (wall clock) time (h:mm:ss or m:ss)'),
            'peak_rss_kib':int(field('Maximum resident set size (kbytes)')),
            'major_page_faults':int(field('Major (requiring I/O) page faults'))}
    print(json.dumps({'status':'PASS','roots':roots,'objects':objects,
        'dependency_run':48534115645,'dependency_artifact':16400267409,
        'scope':'Three elementary support estimates for 0<a<1/2. Critical-line geometry remains an explicit hypothesis. No GRH provider, zero-family summability, negative-shift explicit-formula identity, MiddlePremises cell, or independent replay is established.'},indent=2))


if __name__=='__main__':
    main()
