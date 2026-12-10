import tempfile
import unittest
from pathlib import Path
import audit

def good_log():
    return "\n".join(r + " : Prop\n'" + r + "' depends on axioms: [propext, Classical.choice, Quot.sound]" for r in audit.ROOTS)

class GateControls(unittest.TestCase):
    def test_complete_log(self):
        self.assertEqual(len(audit.verify_log(good_log())), 6)
    def test_informational_warning(self):
        self.assertEqual(len(audit.verify_log(good_log() + "\nwarning: unused variable")), 6)
    def test_missing_root(self):
        with self.assertRaises(ValueError):
            audit.verify_log(good_log().replace("'" + audit.ROOTS[-1] + "'", "'other'"))
    def test_duplicate_axiom_record(self):
        with self.assertRaises(ValueError):
            audit.verify_log(good_log() + "\n'" + audit.ROOTS[0] + "' depends on axioms: []")
    def test_nonstandard_axiom(self):
        with self.assertRaises(ValueError):
            audit.verify_log(good_log().replace("Quot.sound", "newAssumption", 1))
    def test_lean_error(self):
        with self.assertRaises(ValueError):
            audit.verify_log(good_log() + "\nTarget.lean:5:1: error: failed")
    def test_admitted_warning(self):
        with self.assertRaises(ValueError):
            audit.verify_log(good_log() + "\nwarning: declaration uses 'sorry'")
    def test_implicit_type_binder(self):
        text = good_log().replace(audit.ROOTS[2] + " : Prop", audit.ROOTS[2] + " {f n y : Nat} : Prop")
        self.assertEqual(len(audit.verify_log(text)), 6)
    def test_instance_type_binder(self):
        text = good_log().replace(audit.ROOTS[2] + " : Prop", audit.ROOTS[2] + " [Nonempty Nat] : Prop")
        self.assertEqual(len(audit.verify_log(text)), 6)
    def test_explicit_type_binder(self):
        text = good_log().replace(audit.ROOTS[2] + " : Prop", audit.ROOTS[2] + " (n : Nat) : Prop")
        self.assertEqual(len(audit.verify_log(text)), 6)
    def test_missing_type_record(self):
        with self.assertRaises(ValueError):
            audit.verify_log(good_log().replace(audit.ROOTS[2] + " : Prop", ""))
    def test_duplicate_type_record(self):
        with self.assertRaises(ValueError):
            audit.verify_log(good_log() + "\n" + audit.ROOTS[2] + " {n : Nat} : Prop")
    def test_type_name_prefix_not_accepted(self):
        text = good_log().replace(audit.ROOTS[2] + " : Prop", audit.ROOTS[2] + "Extra {n : Nat} : Prop")
        with self.assertRaises(ValueError):
            audit.verify_log(text)
    def test_invalid_type_delimiter(self):
        text = good_log().replace(audit.ROOTS[2] + " : Prop", audit.ROOTS[2] + " arbitrary text")
        with self.assertRaises(ValueError):
            audit.verify_log(text)
    def test_native_source(self):
        text = (Path(__file__).parent / "W09ConductorSaving.lean").read_text()
        with self.assertRaises(ValueError):
            audit.verify_source(text + "\nnative_decide\n", audit.MODULE_ROOTS["W09ConductorSaving"])
    def test_exact_sources(self):
        for m, roots in audit.MODULE_ROOTS.items():
            audit.verify_source((Path(__file__).parent / (m + ".lean")).read_text(), roots)
    def test_missing_compiled_file(self):
        with tempfile.TemporaryDirectory() as d:
            out = Path(d)
            (out / "build").mkdir()
            (out / "build/summary.json").write_text('{"root":"W09AnalyticAudit","accepted":["W09AnalyticAudit"],"failed":[],"pending":[]}')
            (out / "targets.txt").write_text("\n".join(audit.ROOTS) + "\n")
            for m in audit.MODULE_ROOTS:
                (out / (m + ".lean")).write_text((Path(__file__).parent / (m + ".lean")).read_text())
            (out / "kernel.log").write_text(good_log())
            with self.assertRaises(ValueError):
                audit.audit(out)

if __name__ == "__main__":
    unittest.main()
