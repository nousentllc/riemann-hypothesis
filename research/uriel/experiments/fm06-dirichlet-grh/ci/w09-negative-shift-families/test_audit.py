#!/usr/bin/env python3
"""Synthetic negative controls for audit.py; these are NOT Lean/K evidence.

Usage: python test_audit.py [path/to/accepted/analytic/audit.py]
The actual accepted verifier is copied into each temporary fixture. No fixture
object is a Lean object, and no fixture receipt claims mathematical acceptance.
"""
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('continuation_audit_under_test', HERE / 'audit.py')
auditor = importlib.util.module_from_spec(spec)
spec.loader.exec_module(auditor)
VERIFIER = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else HERE.parent / 'accepted/analytic/audit.py'
if not VERIFIER.is_file():
    raise SystemExit('Actual accepted verifier is required: ' + str(VERIFIER))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def readj(path):
    return json.loads(path.read_text())


def writej(path, obj):
    path.write_text(json.dumps(obj, indent=2) + '\n')


def fixture(base):
    out, accepted = base / 'out', base / 'accepted'
    out.mkdir()
    (accepted / 'analytic').mkdir(parents=True)
    shutil.copyfile(VERIFIER, accepted / 'analytic/audit.py')
    writej(accepted / 'analytic-recovery.json', {'status': 'PASS', 'fixture_only': True})
    source = out / 'Fixture.lean'
    source.write_text('import Mathlib\n\nnamespace Fixture\n'
                      '/- This nested /- sorry -/ comment is inert. -/\n'
                      'theorem root : True := by trivial\nend Fixture\n')
    writej(out / 'protocol.json', {
        'scope': 'SYNTHETIC AUDIT CONTROL ONLY; NO K EVIDENCE',
        'modules': [{'name': 'Fixture', 'source_sha256': sha(source),
                     'imports': ['Mathlib'], 'declarations': ['root'],
                     'roots': ['Fixture.root']}]})
    (out / 'targets.txt').write_text('Fixture.root\n')
    audit_source = out / 'W09ContinuationAudit.lean'
    audit_source.write_text('import Fixture\n\n#check Fixture.root\n#print axioms Fixture.root\n')
    records = []
    for name in ('Fixture', 'W09ContinuationAudit'):
        (out / (name + '.olean')).write_bytes(b'SYNTHETIC CONTROL - NOT A LEAN OBJECT\n')
        (out / (name + '.log')).write_text('')
        records.append({'name': name, 'exit_code': 0,
                        'source_sha256': sha(out / (name + '.lean'))})
    writej(out / 'compile-summary.json', {'status': 'PASS', 'modules': records})
    (out / 'W09ContinuationAudit.log').write_text(
        'Fixture.root : True\n'
        "'Fixture.root' depends on axioms: [propext, Classical.choice, Quot.sound]\n")
    return out, accepted


def change_summary(out, fn):
    path = out / 'compile-summary.json'
    value = readj(path)
    fn(value)
    writej(path, value)


def replace_source(out, old, new, repin=False):
    path = out / 'Fixture.lean'
    path.write_text(path.read_text().replace(old, new))
    if repin:
        protocol = readj(out / 'protocol.json')
        protocol['modules'][0]['source_sha256'] = sha(path)
        writej(out / 'protocol.json', protocol)
        change_summary(out, lambda s: s['modules'][0].update(source_sha256=sha(path)))


def replace_log(out, old, new):
    path = out / 'W09ContinuationAudit.log'
    path.write_text(path.read_text().replace(old, new))


CASES = [
    ('missing target inventory', lambda o, a: (o / 'targets.txt').write_text(''), 'exact target inventory'),
    ('missing type record', lambda o, a: replace_log(o, 'Fixture.root : True\n', ''), 'type record'),
    ('missing axiom record', lambda o, a: (o / 'W09ContinuationAudit.log').write_text('Fixture.root : True\n'), 'axiom record'),
    ('duplicate axiom record', lambda o, a: replace_log(o, "'Fixture.root' depends", "'Fixture.root' does not depend on any axioms\n'Fixture.root' depends"), 'axiom record'),
    ('unexpected axiom', lambda o, a: replace_log(o, 'Quot.sound', 'Unauthorized.assumption'), 'unexpected axioms'),
    ('incorrect source pin', lambda o, a: replace_source(o, 'by trivial', 'by simp'), 'source pin'),
    ('incorrect import inventory', lambda o, a: replace_source(o, 'import Mathlib', 'import Mathlib.Analysis.SpecialFunctions.Pow.Real', True), 'import inventory'),
    ('incorrect declaration inventory', lambda o, a: replace_source(o, 'theorem root', 'theorem other', True), 'declaration inventory'),
    ('failed module exit', lambda o, a: change_summary(o, lambda s: s['modules'][0].update(exit_code=1)), 'compiler exit'),
    ('failed audit exit', lambda o, a: change_summary(o, lambda s: s['modules'][-1].update(exit_code=124)), 'audit module exit'),
    ('failed summary status', lambda o, a: change_summary(o, lambda s: s.update(status='FAIL')), 'all requested modules'),
    ('incorrect compiled source hash', lambda o, a: change_summary(o, lambda s: s['modules'][0].update(source_sha256='0' * 64)), 'compiled source hash'),
    ('incorrect compiled audit hash', lambda o, a: change_summary(o, lambda s: s['modules'][-1].update(source_sha256='0' * 64)), 'compiled audit source hash'),
    ('duplicate compilation record', lambda o, a: change_summary(o, lambda s: s['modules'].append(s['modules'][0].copy())), 'exact compilation record inventory'),
    ('missing compiled object', lambda o, a: (o / 'Fixture.olean').unlink(), 'compiled object'),
    ('empty compiled object', lambda o, a: (o / 'Fixture.olean').write_bytes(b''), 'compiled object'),
    ('missing compiled audit object', lambda o, a: (o / 'W09ContinuationAudit.olean').unlink(), 'compiled audit object'),
    ('empty compiled audit object', lambda o, a: (o / 'W09ContinuationAudit.olean').write_bytes(b''), 'compiled audit object'),
    ('Lean module diagnostic', lambda o, a: (o / 'Fixture.log').write_text('Fixture.lean:1:0: error [lean.unknownIdentifier]: bad\n'), 'Lean error'),
    ('Lean audit diagnostic', lambda o, a: (o / 'W09ContinuationAudit.log').write_text('error: failed\n'), 'Lean error diagnostic'),
    ('admitted module diagnostic', lambda o, a: (o / 'Fixture.log').write_text("warning: declaration uses 'sorry'\n"), 'admitted proof'),
    ('admitted source', lambda o, a: replace_source(o, 'by trivial', 'by sorry', True), 'admitted proof form'),
    ('native source evaluation', lambda o, a: replace_source(o, 'by trivial', 'by native_decide', True), 'admitted proof form'),
    ('kernel bypass setting', lambda o, a: replace_source(o, 'namespace Fixture', 'set_option debug.skipKernelTC true\nnamespace Fixture', True), 'unapproved elaborator/runtime operation'),
    ('incorrect audit source', lambda o, a: (o / 'W09ContinuationAudit.lean').write_text('import Fixture\n'), 'exact audit source'),
    ('failed accepted recovery', lambda o, a: writej(a / 'analytic-recovery.json', {'status': 'FAIL'}), 'accepted analytic recovery'),
]


def main():
    with tempfile.TemporaryDirectory(prefix='w09-audit-fixtures-') as root:
        root = Path(root)
        base = root / 'positive'
        base.mkdir()
        out, accepted = fixture(base)
        result = auditor.audit(out, accepted)
        if result.get('status') != 'PASS' or result.get('independent_replay') != 'NOT_RUN':
            raise RuntimeError('Synthetic positive fixture failed')
        passed = []
        for index, (name, mutate, message) in enumerate(CASES):
            base = root / str(index)
            base.mkdir()
            out, accepted = fixture(base)
            mutate(out, accepted)
            try:
                auditor.audit(out, accepted)
            except ValueError as exc:
                if message not in str(exc):
                    raise RuntimeError(name + ': wrong rejection: ' + str(exc)) from exc
            else:
                raise RuntimeError(name + ': accepted invalid synthetic fixture')
            passed.append(name)
    print(json.dumps({'status': 'PASS', 'scope': 'SYNTHETIC AUDIT CONTROLS, NOT K EVIDENCE',
                      'positive_controls': 1, 'negative_controls': len(passed),
                      'negative_control_names': passed, 'accepted_verifier_sha256': sha(VERIFIER)}, indent=2))


if __name__ == '__main__':
    main()
