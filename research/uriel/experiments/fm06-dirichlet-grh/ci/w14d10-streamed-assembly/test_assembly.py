#!/usr/bin/env python3
"""Rejection controls for receipt selection, source identity and Lean diagnostics."""
import copy
import json
import pathlib
import subprocess
import sys
import tempfile
import unittest

import assemble
import audit


def fixture(count=100):
    records = []
    for i in range(count):
        tag = f"B10000000Y167Batch{i:03d}"
        records.append({"batch": i, "lo": 3 + (assemble.B - 2) * i // 100,
                        "hi": 2 + (assemble.B - 2) * (i + 1) // 100,
                        "module": "OddScale" + tag,
                        "root": f"FM06.OddScale.{tag}.excluded",
                        "run_attempt": 1, "job_id": i + 100, "artifact_id": i + 200,
                        "artifact_name": f"fm06-w14-odd-packed-10m-batch-{i}-{assemble.RUN}-1",
                        "zip_bytes": 100, "import_bytes": 200,
                        "source_sha256": "a" * 64, "olean_sha256": "b" * 64,
                        "artifact_sha256": "c" * 64})
    return {"status": "PASS", "run": assemble.RUN, "pin": assemble.PIN,
            "module_count": 21 * count, "import_bytes": 200 * count, "batches": records}


RESOURCE = """Elapsed (wall clock) time (h:mm:ss or m:ss): 0:01.20
Maximum resident set size (kbytes): 123
Major (requiring I/O) page faults: 4
Minor (reclaiming a frame) page faults: 5
Exit status: 0
"""


class AssemblyTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.out = pathlib.Path(self.temp.name)
        self.receipt = fixture()
        (self.out / "recovery-receipt.json").write_text(json.dumps(self.receipt))
        self.module = assemble.generate(self.out, 100)
        self.root = "FM06.OddScale.B10000000Y167.completeOdd"
        self.log = f"'{self.root}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        (self.out / (self.module + ".log")).write_text(self.log)
        (self.out / (self.module + "-resource.log")).write_text(RESOURCE)
        (self.out / (self.module + ".olean")).write_bytes(b"synthetic auditor test fixture")

    def test_full_endpoint_and_import_count(self):
        source = (self.out / (self.module + ".lean")).read_text()
        self.assertIn("(hf : f ≤ 10000000)", source)
        self.assertEqual(source.count("import OddScale"), 100)
        self.assertEqual(source.count(".excluded (by omega) (by omega)"), 100)
        self.assertEqual(audit.audit(self.out, self.module)["status"], "PASS")

    def test_prefix_frontiers(self):
        receipt = fixture(20)
        for n, endpoint in ((5, 500001), (10, 1000001), (20, 2000001)):
            _, plan = assemble.render(assemble.selected(receipt, n), n)
            self.assertEqual(plan["conductor_hi"], endpoint)

    def test_wrong_source(self):
        self.receipt["pin"] = "d" * 40
        with self.assertRaises(ValueError):
            assemble.selected(self.receipt, 100)

    def test_missing_batch(self):
        self.receipt["batches"].pop()
        with self.assertRaises(ValueError):
            assemble.selected(self.receipt, 100)

    def test_interval_gap(self):
        self.receipt["batches"][50]["lo"] += 1
        with self.assertRaises(ValueError):
            assemble.selected(self.receipt, 100)

    def test_root_substitution(self):
        self.receipt["batches"][50]["root"] = self.root
        with self.assertRaises(ValueError):
            assemble.selected(self.receipt, 100)

    def test_duplicate_original_identity(self):
        self.receipt["batches"][50]["artifact_id"] = self.receipt["batches"][49]["artifact_id"]
        with self.assertRaises(ValueError):
            assemble.selected(self.receipt, 100)

    def test_wrong_attempt_name(self):
        self.receipt["batches"][50]["run_attempt"] = 2
        with self.assertRaises(ValueError):
            assemble.selected(self.receipt, 100)

    def test_changed_generated_source(self):
        path = self.out / (self.module + ".lean")
        path.write_text(path.read_text().replace("f ≤ 10000000", "f ≤ 9999999"))
        with self.assertRaises(ValueError):
            audit.audit(self.out, self.module)

    def test_coded_diagnostic(self):
        (self.out / (self.module + ".log")).write_text("x.lean:1:1: error(lean.unknownIdentifier): bad\n" + self.log)
        with self.assertRaises(ValueError):
            audit.audit(self.out, self.module)

    def test_plain_diagnostic(self):
        (self.out / (self.module + ".log")).write_text("error: bad\n" + self.log)
        with self.assertRaises(ValueError):
            audit.audit(self.out, self.module)

    def test_duplicate_root(self):
        (self.out / (self.module + ".log")).write_text(self.log * 2)
        with self.assertRaises(ValueError):
            audit.audit(self.out, self.module)

    def test_unexpected_axiom(self):
        (self.out / (self.module + ".log")).write_text(self.log.replace("propext", "fabricatedPremise"))
        with self.assertRaises(ValueError):
            audit.audit(self.out, self.module)

    def test_nonzero_exit(self):
        (self.out / (self.module + "-resource.log")).write_text(RESOURCE.replace("Exit status: 0", "Exit status: 137"))
        with self.assertRaises(ValueError):
            audit.audit(self.out, self.module)

    def test_import_probe_inventory(self):
        module = "OddScaleImports100"
        text = "\n".join(r["root"] + " : Prop" for r in self.receipt["batches"]) + "\n"
        (self.out / (module + ".log")).write_text(text)
        (self.out / (module + "-resource.log")).write_text(RESOURCE)
        (self.out / (module + ".olean")).write_bytes(b"synthetic import audit fixture")
        self.assertEqual(audit.audit(self.out, module)["imported_batch_count"], 100)
        (self.out / (module + ".log")).write_text("\n".join(text.splitlines()[:-1]))
        with self.assertRaises(ValueError):
            audit.audit(self.out, module)

    def test_optimized_python_keeps_rejections(self):
        (self.out / (self.module + ".log")).write_text(self.log.replace("propext", "sorryAx"))
        command = [sys.executable, "-O", str(pathlib.Path(audit.__file__)), str(self.out), self.module]
        result = subprocess.run(command, capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, "")
        self.assertIn("Lean diagnostic", result.stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)
