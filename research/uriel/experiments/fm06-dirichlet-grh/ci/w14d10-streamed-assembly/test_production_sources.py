"""Offline controls for effective attempts and artifact identity."""
import unittest
import tempfile, os
from pathlib import Path
from unittest.mock import patch
import production_sources as source
from production_sources import select, asset_name, RUN, PIN, BRANCH, REPO


class TestInventory(unittest.TestCase):
    def setUp(self):
        self.meta = dict(id=RUN, head_sha=PIN, head_branch=BRANCH, run_attempt=2,
                         head_repository={"full_name":REPO}, repository={"id":77}, event="push",
                         path=".github/workflows/fm06-w14-odd-packed-10m.yml",
                         status="completed",conclusion="success")
        self.jobs = [dict(id=100+i, name=f"kernel ({i})", run_id=RUN, head_sha=PIN, head_branch=BRANCH,
                          run_attempt=1, status="completed", conclusion="success") for i in range(100)]
        self.artifacts = [dict(id=1000+i, name=f"fm06-w14-odd-packed-10m-batch-{i}-{RUN}-1",
            size_in_bytes=999, digest="sha256:"+"a"*64, expired=False, expires_at="later",
            workflow_run=dict(id=RUN, head_sha=PIN, head_branch=BRANCH,
                              repository_id=77,head_repository_id=77)) for i in range(100)]
        self.jobs.insert(0,dict(self.jobs[5],id=999,run_attempt=2))
        self.artifacts.append(dict(self.artifacts[5],id=777,name=f"fm06-w14-odd-packed-10m-batch-5-{RUN}-2"))

    def get(self, limit=100):
        return select(self.meta,self.jobs,self.artifacts,limit)

    def test_mixed_attempts(self):
        s=self.get()
        self.assertEqual((s[5]["id"],s[5]["job_id"],s[4]["run_attempt"]), (777,999,1))
        self.assertIn("-a2-artifact-777",asset_name(s[5]))

    def test_never_use_stale_success(self):
        self.jobs[0]["conclusion"]="failure"
        self.assertNotIn(5,self.get(None))
        self.assertRaises(ValueError,self.get,20)

    def test_no_missing_attempt_fallback(self):
        self.artifacts.pop()
        self.assertRaises(ValueError,self.get)

    def test_duplicate_job(self):
        self.jobs.append(self.jobs[0])
        self.assertRaises(ValueError,self.get)

    def test_duplicate_archive(self):
        self.artifacts.append(self.artifacts[-1])
        self.assertRaises(ValueError,self.get)

    def test_head(self):
        self.artifacts[-1]["workflow_run"]["head_sha"]="bad"
        self.assertRaises(ValueError,self.get)

    def test_digest(self):
        self.artifacts[-1]["digest"]="sha256:"
        self.assertRaises(ValueError,self.get)

    def test_endpoint_accept_headers(self):
        with tempfile.TemporaryDirectory() as t, patch.dict(os.environ, {"GH_TOKEN":"test"}):
            dst=Path(t)/"a";dst.write_bytes(b"abc")
            def request(cmd,input,check):
                self.assertIn("--location",cmd)
                self.assertEqual(input,b"Authorization: Bearer test\nAccept: "+self.accept+b"\n")
            with patch.object(source.subprocess, "run", side_effect=request):
                self.accept=b"application/vnd.github+json"
                source.get("actions/artifacts/1/zip",dst,source.sha(dst),3)
                self.accept=b"application/octet-stream"
                source.get("releases/assets/1",dst,source.sha(dst),3)

    def test_partial(self):
        self.meta.update(status="in_progress",conclusion=None)
        self.jobs[-1].update(status="queued",conclusion=None)
        self.assertEqual(len(self.get(None)),99)
        self.assertEqual(len(self.get(20)),20)
        self.assertRaises(ValueError,self.get)


if __name__ == "__main__":
    unittest.main()
