#!/usr/bin/env python3
"""Audit the exact continuation module inventory and terminal Lean receipts."""
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_comments(text):
    """Remove nested Lean comments while preserving line boundaries and strings."""
    out, i, depth, string = [], 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                depth += 1; out.extend('  '); i += 2
            elif text.startswith('-/', i):
                depth -= 1; out.extend('  '); i += 2
            else:
                out.append('\n' if text[i] == '\n' else ' '); i += 1
        elif string:
            out.append(text[i])
            if text[i] == '\\' and i + 1 < len(text):
                i += 1; out.append(text[i])
            elif text[i] == '"':
                string = False
            i += 1
        elif text.startswith('/-', i):
            depth = 1; out.extend('  '); i += 2
        elif text.startswith('--', i):
            while i < len(text) and text[i] != '\n':
                out.append(' '); i += 1
        else:
            if text[i] == '"':
                string = True
            out.append(text[i]); i += 1
    require(depth == 0 and not string, 'unterminated comment/string')
    return ''.join(out)


def audit(out, accepted):
    protocol = json.loads((out / 'protocol.json').read_text())
    require(json.loads((accepted / 'analytic-recovery.json').read_text())['status'] == 'PASS',
            'accepted analytic recovery')
    spec = importlib.util.spec_from_file_location('accepted_auditor', accepted / 'analytic/audit.py')
    verifier = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verifier)
    summary = json.loads((out / 'compile-summary.json').read_text())
    require(summary['status'] == 'PASS', 'all requested modules must compile')
    require([x['name'] for x in summary['modules']] ==
            [m['name'] for m in protocol['modules']] + ['W09ContinuationAudit'],
            'exact compilation record inventory')
    objects = {}
    for module in protocol['modules']:
        name = module['name']
        source = out / (name + '.lean')
        text = strip_comments(source.read_text())
        require(digest(source) == module['source_sha256'], 'source pin ' + name)
        require(re.findall(r'(?m)^import\s+([\w.]+)\s*$', text) == module['imports'],
                'import inventory ' + name)
        decls = re.findall(r'(?m)^(?:noncomputable\s+)?(?:theorem|lemma|def)\s+(\w+)\b', text)
        require(decls == module['declarations'], 'declaration inventory ' + name)
        require(not re.search(r'\b(?:sorry|admit|sorryAx|native_decide)\b', text), 'admitted proof form')
        require(not re.search(r'(?m)^\s*(?:axiom|opaque|unsafe)\b', text), 'unapproved declaration form')
        require(not re.search(r'skipKernelTC|debug\.|trustLevel|implemented_by|extern|run_cmd|run_elab|#eval', text),
                'unapproved elaborator/runtime operation')
        obj = out / (name + '.olean')
        require(obj.is_file() and obj.stat().st_size > 0, 'compiled object ' + name)
        entry = next(x for x in summary['modules'] if x['name'] == name)
        require(entry['exit_code'] == 0, 'compiler exit ' + name)
        require(entry['source_sha256'] == digest(source), 'compiled source hash ' + name)
        require(not verifier.ERROR.search((out / (name + '.log')).read_text()), 'Lean error ' + name)
        require(not verifier.ADMITTED.search((out / (name + '.log')).read_text()), 'admitted proof ' + name)
        objects[name] = {'source_sha256': digest(source), 'olean_sha256': digest(obj),
                         'olean_bytes': obj.stat().st_size, 'resource': entry}
    targets = [r for m in protocol['modules'] for r in m['roots']]
    require((out / 'targets.txt').read_text().splitlines() == targets, 'exact target inventory')
    expected_audit = ''.join('import ' + m['name'] + '\n' for m in protocol['modules']) + '\n' + \
        ''.join('#check ' + r + '\n#print axioms ' + r + '\n' for r in targets)
    require((out / 'W09ContinuationAudit.lean').read_text() == expected_audit, 'exact audit source')
    audit_entry = next(x for x in summary['modules'] if x['name'] == 'W09ContinuationAudit')
    require(audit_entry['exit_code'] == 0, 'audit module exit')
    require(audit_entry['source_sha256'] == digest(out / 'W09ContinuationAudit.lean'),
            'compiled audit source hash')
    audit_object = out / 'W09ContinuationAudit.olean'
    require(audit_object.is_file() and audit_object.stat().st_size > 0, 'compiled audit object')
    roots = verifier.verify_log((out / 'W09ContinuationAudit.log').read_text(), targets)
    return {'status': 'PASS', 'roots': roots, 'objects': objects,
            'audit_object_sha256': digest(audit_object),
            'dependency_run': 48534115645, 'dependency_artifact': 16400267409,
            'scope': protocol['scope'], 'explicit_hypotheses_remain': True,
            'independent_replay': 'NOT_RUN'}


if __name__ == '__main__':
    print(json.dumps(audit(Path(sys.argv[1]), Path(sys.argv[2])), indent=2))
