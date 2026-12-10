"""Negative controls for exact recovery identity; no simulated Lean verdicts."""
import copy
import tempfile
import unittest
from pathlib import Path

from recover_accepted import compare_production, extract


class RecoveryTests(unittest.TestCase):
    def receipt(self):
        return dict(status="PASS", run=1, pin="pin", import_bytes=100, module_count=2100,
                    group_and_batch_root_count=315107,
                    batches=[dict(batch=i, olean_sha256=str(i), origin="actions") for i in range(100)])

    def test_matching_receipt(self):
        original = self.receipt()
        compare_production(original, copy.deepcopy(original))

    def test_archival_origin_only(self):
        original = self.receipt()
        current = copy.deepcopy(original)
        current["batches"][0]["origin"] = "draft:accepted-byte-copy"
        compare_production(original, current)

    def test_changed_batch(self):
        original = self.receipt()
        current = copy.deepcopy(original)
        current["batches"][50]["olean_sha256"] = "substituted"
        with self.assertRaises(ValueError):
            compare_production(original, current)

    def test_missing_batch(self):
        original = self.receipt()
        current = copy.deepcopy(original)
        current["batches"].pop()
        with self.assertRaises(ValueError):
            compare_production(original, current)

    def test_changed_coverage(self):
        original = self.receipt()
        current = copy.deepcopy(original)
        current["module_count"] = 2099
        with self.assertRaises(ValueError):
            compare_production(original, current)

    def test_wrong_archive(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            archive = path / "bad.zip"
            archive.write_bytes(b"bad")
            with self.assertRaises(ValueError):
                extract(archive, path / "out", "0" * 64, 3)
            self.assertFalse((path / "out").exists())


if __name__ == "__main__":
    unittest.main()
