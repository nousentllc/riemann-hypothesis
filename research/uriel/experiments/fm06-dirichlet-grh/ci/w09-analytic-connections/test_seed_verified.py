"""Adversarial controls for the build-reuse acceptance gate; no Lean proof claims."""
import importlib.util
import json
import tempfile
import unittest
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
BUILDER = HERE / "compat/build_provider.py"
if not BUILDER.is_file():
    BUILDER = HERE.parent / "hosted/compat/build_provider.py"
spec = importlib.util.spec_from_file_location("seed_verified", HERE / "seed_verified.py")
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)


class SeedTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.base = Path(self.tmp.name)
        self.source = self.base / "sources"
        self.source.mkdir()
        self.evidence = self.base / "current"
        self.evidence.mkdir()
        self.sources = {"A": "import Mathlib\n", "B": "import A\n",
                        "W09ConductorSaving": "import A\n",
                        "W09AnalyticAudit": "import B\nimport W09ConductorSaving\n"}
        self.graph = {"A": [], "B": ["A"], "W09ConductorSaving": ["A"],
                      "W09AnalyticAudit": ["B", "W09ConductorSaving"]}
        self.version = b"Lean (version 4.35.0, x86_64-unknown-linux-gnu, Release)\n"
        self.manifest = {"packages": [{"name": "mathlib", "rev": m.MATHLIB}]}
        (self.evidence / "lean-version.log").write_bytes(self.version)
        (self.evidence / "lake-manifest.json").write_text(json.dumps(self.manifest))
        for module, source in self.sources.items():
            (self.source / (module + ".lean")).write_text(source)
        self.files = {
            "protocol/compat/build_provider.py": BUILDER.read_bytes(),
            "lean-version.log": self.version,
            "lake-manifest.json": json.dumps(self.manifest).encode(),
            "build/graph.json": json.dumps(self.graph).encode(),
            "build/summary.json": json.dumps({"root": "W09AnalyticAudit", "accepted": ["A", "B"],
                                               "failed": ["W09ConductorSaving"],
                                               "pending": ["W09AnalyticAudit"]}).encode(),
        }
        records, inventory = [], []
        for module, source in self.sources.items():
            data = source.encode()
            self.files["sources/" + module + ".lean"] = data
            inventory.append({"path": module + ".lean", "sha256": m.sha(data)})
            if module in {"A", "B"}:
                self.files["build/lib/" + module + ".olean"] = b"fixture object; not a Lean proof"
                self.files["build/logs/" + module + ".log"] = b""
                records.append({"module": module, "exit": 0, "source_sha256": m.sha(data),
                                "command": ["/home/runner/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean",
                                            *m.OPTIONS, "-o", "/tmp/build/lib/" + module + ".olean",
                                            module + ".lean"]})
        self.files["prepared-source-inventory.json"] = json.dumps(inventory).encode()
        self.files["build/build.jsonl"] = "".join(json.dumps(r) + "\n" for r in records).encode()

    def invoke(self, digest=None):
        archive = self.base / "prior.zip"
        with zipfile.ZipFile(archive, "w") as z:
            for name, data in self.files.items():
                z.writestr(name, data)
        return m.seed(archive, digest or m.sha(archive.read_bytes()), self.source,
                      self.base / "build", self.evidence)

    def test_valid_dependency_closed_subset(self):
        result = self.invoke()
        self.assertEqual([r["module"] for r in result["seeded"]], ["A", "B"])
        self.assertEqual(result["rebuild"], ["W09AnalyticAudit", "W09ConductorSaving"])

    def test_changed_dependency_excludes_dependents(self):
        (self.source / "A.lean").write_text(self.sources["A"] + "-- changed\n")
        self.assertEqual(self.invoke()["seeded"], [])

    def test_wrong_archive_digest_rejected(self):
        with self.assertRaisesRegex(ValueError, "artifact SHA256"):
            self.invoke("0" * 64)

    def test_changed_manifest_rejected(self):
        (self.evidence / "lake-manifest.json").write_text('{"packages": []}')
        with self.assertRaisesRegex(ValueError, "manifest mismatch"):
            self.invoke()

    def test_changed_compiler_version_rejected(self):
        (self.evidence / "lean-version.log").write_text("Lean 4.36.0\n")
        with self.assertRaisesRegex(ValueError, "version identity"):
            self.invoke()

    def test_bad_log_rejected(self):
        self.files["build/logs/A.log"] = b"A.lean:4:2: error: failed\n"
        with self.assertRaisesRegex(ValueError, "rejected diagnostic"):
            self.invoke()

    def test_missing_object_rejected(self):
        del self.files["build/lib/B.olean"]
        with self.assertRaisesRegex(ValueError, "missing successful object"):
            self.invoke()

    def test_changed_build_source_record_rejected(self):
        self.files["build/build.jsonl"] = self.files["build/build.jsonl"].replace(
            m.sha(self.sources["A"].encode()).encode(), b"0" * 64)
        with self.assertRaisesRegex(ValueError, "source/build/inventory"):
            self.invoke()

    def test_changed_graph_rejected(self):
        (self.source / "B.lean").write_text("import Mathlib\n")
        with self.assertRaisesRegex(ValueError, "import graph changed"):
            self.invoke()


if __name__ == "__main__":
    unittest.main()
