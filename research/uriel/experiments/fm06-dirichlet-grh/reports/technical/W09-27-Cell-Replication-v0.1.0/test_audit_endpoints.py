import unittest
from pathlib import Path
from audit_endpoints import verify

ROOT=Path(__file__).resolve().parent
roots=(ROOT/'targets.txt').read_text().splitlines()
lines=["'"+r+"' depends on axioms: [propext, Classical.choice, Quot.sound]" for r in roots]

class AuditTests(unittest.TestCase):
    def test_valid(self):self.assertEqual(len(verify('\n'.join(lines),roots)),30)
    def test_missing(self):
        with self.assertRaises(ValueError):verify('\n'.join(lines[1:]),roots)
    def test_duplicate(self):
        with self.assertRaises(ValueError):verify('\n'.join(lines+lines[:1]),roots)
    def test_custom(self):
        with self.assertRaises(ValueError):verify('\n'.join(lines).replace('propext','Injected'),roots)
    def test_sorry(self):
        with self.assertRaises(ValueError):verify('\n'.join(lines).replace('propext','sorryAx'),roots)
    def test_plain_error(self):
        with self.assertRaises(ValueError):verify('\n'.join(lines)+'\nfile.lean:10:2: error: recovery',roots)
    def test_coded_error(self):
        with self.assertRaises(ValueError):verify('\n'.join(lines)+'\nfile.lean:10:2: error[lean.unknownIdentifier]: recovery',roots)
    def test_admitted_warning(self):
        with self.assertRaises(ValueError):verify('\n'.join(lines)+'\nfile.lean:10:2: warning: declaration uses sorry',roots)
    def test_coded_admitted_warning(self):
        with self.assertRaises(ValueError):verify('\n'.join(lines)+"\nfile.lean:10:2: warning (lean.usesSorry): declaration uses 'sorry'",roots)
    def test_benign_linter(self):
        self.assertEqual(len(verify('\n'.join(lines)+"\nfile.lean:10:2: warning: Variable name `hL` is not explicitly referenced.",roots)),30)
    def test_coded_benign_linter(self):
        self.assertEqual(len(verify('\n'.join(lines)+"\nfile.lean:10:2: warning [linter.unusedVariables]: Variable name `hL` is not explicitly referenced.",roots)),30)
    def test_parenthesized_error(self):
        with self.assertRaises(ValueError):verify('\n'.join(lines)+'\nfile.lean:10:2: error (lean.unknownIdentifier): recovery',roots)
    def test_spaced_bracketed_error(self):
        with self.assertRaises(ValueError):verify('\n'.join(lines)+'\nfile.lean:10:2: error [lean.unknownIdentifier]: recovery',roots)

if __name__=='__main__':unittest.main()
