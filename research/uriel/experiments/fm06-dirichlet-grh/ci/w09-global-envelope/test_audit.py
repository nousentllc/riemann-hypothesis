"""Test the auditor with the actual kernel log and controlled mutations."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(sys.argv[1]).resolve()
MODE = sys.argv[2:]
if MODE not in ([], ["lower"]):
    raise ValueError("invalid mode")
NAMESPACE = "FM06.W09.UniformTail." if (ROOT / "W09UniformTail.lean").exists() else "FM06.W09.Global."
SOURCE = "W09UniformTail.lean" if "UniformTail" in NAMESPACE else "W09CoefficientLower.lean" if MODE else "W09GlobalEnvelope.lean"
NAMES = json.loads((ROOT / "roots.json").read_text())
if MODE:
    NAMES = ["belowTwoFails", "WeakUniversal", "coefficientLower"]
KEY = NAMESPACE + NAMES[0]
LINE = next(s for s in (ROOT / "kernel.log").read_text().splitlines() if s.startswith("'" + KEY + "' "))


class AuditTests(unittest.TestCase):
    def check_case(self, mutate=None, expected=False):
        for optimization in ([], ["-O"]):
            with self.subTest(optimization=optimization), tempfile.TemporaryDirectory() as tmp:
                p = Path(tmp)
                for name in ("audit.py", "roots.json", "kernel.log"):
                    shutil.copyfile(ROOT / name, p / name)
                for file in ROOT.glob("*.lean"):
                    shutil.copyfile(file, p / file.name)
                if mutate:
                    mutate(p)
                r = subprocess.run([sys.executable, *optimization, str(p / "audit.py"), str(p), *MODE],
                                   capture_output=True, text=True, timeout=15)
                if expected:
                    self.assertEqual(r.returncode, 0, r.stderr)
                    d = json.loads(r.stdout)
                    self.assertEqual(d["status"], "PASS")
                    self.assertEqual(set(d["roots"]), {NAMESPACE + n for n in NAMES})
                else:
                    self.assertNotEqual(r.returncode, 0, r.stdout)
                    self.assertEqual(r.stdout, "")
                    self.assertIn("ValueError", r.stderr)

    def append_log(self, s):
        return lambda p: (p / "kernel.log").write_text((p / "kernel.log").read_text() + "\n" + s + "\n")

    def append_source(self, s):
        return lambda p: (p / SOURCE).write_text((p / SOURCE).read_text() + "\n" + s + "\n")

    def replace_line(self, new):
        return lambda p: (p / "kernel.log").write_text((p / "kernel.log").read_text().replace(LINE, new, 1))

    def test_actual_kernel_log(self):
        self.check_case(expected=True)

    def test_no_axioms_print_form(self):
        self.check_case(self.replace_line("'" + KEY + "' does not depend on any axioms"), expected=True)

    def test_missing(self):
        self.check_case(self.replace_line(""))

    def test_duplicate(self):
        self.check_case(self.append_log(LINE))

    def test_custom_axiom(self):
        self.check_case(self.replace_line("'" + KEY + "' depends on axioms: [FabricatedOracle]"))

    def test_sorry_axiom(self):
        self.check_case(self.replace_line("'" + KEY + "' depends on axioms: [sorryAx]"))

    def test_plain_error(self):
        self.check_case(self.append_log("X.lean:1:1: error: synthetic"))

    def test_coded_error(self):
        self.check_case(self.append_log("X.lean:1:1: error(lean.unknownIdentifier): synthetic"))

    def test_unsafe_source(self):
        self.check_case(self.append_source("unsafe def unusedControl : Nat := 1"))

    def test_new_axiom_source(self):
        self.check_case(self.append_source("axiom unexpectedControl : False"))

    def test_sorry_source(self):
        self.check_case(self.append_source("example : True := by sorry"))

    def test_admit_source(self):
        self.check_case(self.append_source("example : True := by admit"))

    def test_nested_comments(self):
        self.check_case(self.append_source('/- unsafe /- axiom -/ sorry -/\n-- admit\ndef commentControl := "unsafe axiom sorry admit"'), expected=True)

    def test_missing_print(self):
        self.check_case(lambda p: (p / SOURCE).write_text((p / SOURCE).read_text().replace("#print axioms " + NAMES[0], "-- removed", 1)))

    def test_duplicate_print(self):
        self.check_case(self.append_source("#print axioms " + NAMES[0]))

    def test_duplicate_inventory(self):
        def mutate(p):
            x = json.loads((p / "roots.json").read_text())
            x[1] = x[0]
            (p / "roots.json").write_text(json.dumps(x))
        self.check_case(mutate)

    def test_unterminated_comment(self):
        self.check_case(self.append_source("/- incomplete"))


if __name__ == "__main__":
    unittest.main(argv=[sys.argv[0]], verbosity=2)
