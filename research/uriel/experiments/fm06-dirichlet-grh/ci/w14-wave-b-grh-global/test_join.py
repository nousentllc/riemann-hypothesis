"""Negative controls for byte recovery and join-audit boundaries, not Lean proofs."""
import copy
import json
from pathlib import Path
import tempfile
import unittest

from audit_join import NEW_ROOTS, resource_fields, verify_global_source, verify_remaining_types
from recover_analytic import upstream_closure, validate_pin

HERE = Path(__file__).resolve().parent


class JoinControls(unittest.TestCase):
    def source(self):
        return (HERE / "W14WaveBGRHGlobal.lean").read_text()

    def graph(self):
        return json.loads((HERE / "graph-fixture.json").read_text())

    def pin(self):
        return {"status": "PASS", "repository": "nousentllc/riemann-hypothesis", "attempt": 1,
                "run": 123, "artifact": 456, "artifact_size": 789,
                "source_commit": "a" * 40, "artifact_sha256": "b" * 64,
                "workflow": ".github/workflows/fm06-w09-analytic-connections.yml",
                "artifact_name": "fm06-w09-analytic-connections-123-1"}

    def type_fixture(self):
        # This is a parser control only. It is never used as a compiler receipt.
        return "\n".join(root + " (hm : FM06.W09.Global.MiddlePremises)\n"
                         "    (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) : Target\n'"
                         + root + "' depends on axioms: [propext]" for root in NEW_ROOTS)

    def test_pin_shape(self):
        validate_pin(self.pin())

    def test_pending_pin_rejected(self):
        pin = self.pin(); pin["status"] = "PENDING"
        with self.assertRaises(ValueError):
            validate_pin(pin)

    def test_wrong_artifact_name(self):
        pin = self.pin(); pin["artifact_name"] = "fm06-w09-conductor-only-123-1"
        with self.assertRaises(ValueError):
            validate_pin(pin)

    def test_missing_digest(self):
        pin = self.pin(); pin["artifact_sha256"] = ""
        with self.assertRaises(ValueError):
            validate_pin(pin)

    def test_actual_graph_has_exact_upstream_closure(self):
        self.assertEqual(len(upstream_closure(self.graph())), 140)

    def test_fm06_dependency_cannot_enter_upstream_path(self):
        graph = self.graph(); graph["LLS.Thm11.Main"].append("FM06.PrimeOrder")
        with self.assertRaises(ValueError):
            upstream_closure(graph)

    def test_w09_dependency_cannot_enter_upstream_path(self):
        graph = self.graph(); graph["LLS.Thm11.Main"].append("W09GlobalEnvelope")
        with self.assertRaises(ValueError):
            upstream_closure(graph)

    def test_missing_upstream_object_graph(self):
        graph = self.graph(); del graph["LLS.Thm11.Main"]
        with self.assertRaises(ValueError):
            upstream_closure(graph)

    def test_literal_source_inventory(self):
        verify_global_source(self.source())

    def test_extra_import_rejected(self):
        with self.assertRaises(ValueError):
            verify_global_source("import W09Provider\n" + self.source())

    def test_unapproved_axiom_rejected(self):
        with self.assertRaises(ValueError):
            verify_global_source(self.source() + "\naxiom fake : False\n")

    def test_native_shortcut_rejected(self):
        with self.assertRaises(ValueError):
            verify_global_source(self.source().replace("n hn", "by native_decide", 1))

    def test_missing_actual_finite_use_rejected(self):
        with self.assertRaises(ValueError):
            verify_global_source(self.source().replace("FM06.WaveB.finitePremise hm", "otherPremise hm", 1))

    def test_missing_root_readback_rejected(self):
        with self.assertRaises(ValueError):
            verify_global_source(self.source().replace("#check globalStrict\n", ""))

    def test_global_type_parser_control(self):
        verify_remaining_types(self.type_fixture())

    def test_extra_lls_parameter_rejected(self):
        with self.assertRaises(ValueError):
            verify_remaining_types(self.type_fixture().replace(" : Target", " (hLLS : FM06.W09.Global.LLSOutside) : Target", 1))

    def test_missing_exact_grh_parameter_rejected(self):
        with self.assertRaises(ValueError):
            verify_remaining_types(self.type_fixture().replace("Erdos985.DirichletLNonvanishingRightOfHalf", "OtherGRH", 1))

    def test_timed_out_compile_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "resource.log"
            path.write_text("Exit status: 124\n")
            with self.assertRaises(ValueError):
                resource_fields(path)

    def test_duplicate_exit_record_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "resource.log"
            path.write_text("Exit status: 0\nExit status: 0\n")
            with self.assertRaises(ValueError):
                resource_fields(path)


if __name__ == "__main__":
    unittest.main()
