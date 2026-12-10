"""Synthetic controls for the receipt parser, never evidence of Lean acceptance."""
import unittest
from pathlib import Path

from audit_tail import ALL_ROOTS, MODULE_ROOTS, verify_inventory, verify_log, verify_source

ROOT = Path(__file__).resolve().parent
AXIOM_LINES = ["'" + root + "' depends on axioms: [propext, Classical.choice, Quot.sound]" for root in ALL_ROOTS]
TYPE_LINES = [root.rsplit(".", 1)[1] + " : Prop" for root in ALL_ROOTS]
VALID = "\n".join(TYPE_LINES + AXIOM_LINES)


class AuditTests(unittest.TestCase):
    def test_valid(self):
        self.assertEqual(len(verify_log(VALID, ALL_ROOTS)), 8)

    def test_valid_no_axioms(self):
        text = VALID.replace("depends on axioms: [propext, Classical.choice, Quot.sound]", "does not depend on any axioms")
        self.assertTrue(all(not axioms for axioms in verify_log(text, ALL_ROOTS).values()))

    def test_full_names(self):
        text = "\n".join([root + " : Prop" for root in ALL_ROOTS] + AXIOM_LINES)
        self.assertEqual(len(verify_log(text, ALL_ROOTS)), 8)

    def test_missing_axiom_target(self):
        with self.assertRaises(ValueError):
            verify_log(VALID.replace(AXIOM_LINES[0], ""), ALL_ROOTS)

    def test_duplicate_axiom_target(self):
        with self.assertRaises(ValueError):
            verify_log(VALID + "\n" + AXIOM_LINES[0], ALL_ROOTS)

    def test_missing_type_target(self):
        with self.assertRaises(ValueError):
            verify_log(VALID.replace(TYPE_LINES[0], ""), ALL_ROOTS)

    def test_duplicate_type_target(self):
        with self.assertRaises(ValueError):
            verify_log(VALID + "\n" + TYPE_LINES[0], ALL_ROOTS)

    def test_custom_axiom(self):
        with self.assertRaises(ValueError):
            verify_log(VALID.replace("propext", "Injected"), ALL_ROOTS)

    def test_sorry_axiom(self):
        with self.assertRaises(ValueError):
            verify_log(VALID.replace("propext", "sorryAx"), ALL_ROOTS)

    def test_error_forms(self):
        for diagnostic in ("error:", "error[lean.unknownIdentifier]:", "error [lean.unknownIdentifier]:", "error (lean.unknownIdentifier):"):
            with self.subTest(diagnostic=diagnostic), self.assertRaises(ValueError):
                verify_log(VALID + "\nfile.lean:10:2: " + diagnostic + " recovery", ALL_ROOTS)

    def test_admitted_warning_forms(self):
        for diagnostic in ("warning: declaration uses sorry", "warning (lean.usesSorry): declaration uses 'sorry'", "warning: admitted proof"):
            with self.subTest(diagnostic=diagnostic), self.assertRaises(ValueError):
                verify_log(VALID + "\nfile.lean:10:2: " + diagnostic, ALL_ROOTS)

    def test_benign_linter_forms(self):
        for diagnostic in ("warning:", "warning [linter.unusedVariables]:", "warning (linter.unusedVariables):"):
            with self.subTest(diagnostic=diagnostic):
                self.assertEqual(len(verify_log(VALID + "\nfile.lean:10:2: " + diagnostic + " Variable is not explicitly referenced.", ALL_ROOTS)), 8)

    def test_fixed_inventory(self):
        verify_inventory(ALL_ROOTS)
        for inventory in (ALL_ROOTS[1:], ALL_ROOTS + ALL_ROOTS[:1], ("Injected",) + ALL_ROOTS[1:]):
            with self.subTest(inventory=inventory), self.assertRaises(ValueError):
                verify_inventory(inventory)

    def test_sources_and_commands(self):
        for module, roots in MODULE_ROOTS.items():
            source = (ROOT / (module + ".lean")).read_text()
            verify_source(source, roots)
            for bad in (source.replace("#check ", "-- #check ", 1), source + "\naxiom injected : False\n", source + "\ntheorem injected : True := by sorry\n", source + "\nexample : True := by native_decide\n"):
                with self.subTest(module=module), self.assertRaises(ValueError):
                    verify_source(bad, roots)


if __name__ == "__main__":
    unittest.main()
