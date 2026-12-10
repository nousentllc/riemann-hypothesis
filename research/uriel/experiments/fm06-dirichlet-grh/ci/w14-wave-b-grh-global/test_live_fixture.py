#!/usr/bin/env python3
"""Local wiring controls for the fixture-only OOM repair; no live cgroup claim."""
import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import live_resource_controls as fixture


class FixtureControls(unittest.TestCase):
    def exercise(self, root, oom_result="oom-kill"):
        launches = []
        cleanups = []

        def launch(argv, *, check, timeout):
            self.assertTrue(check)
            self.assertEqual(timeout, 35)
            launches.append(argv)
            out = Path(argv[argv.index("--out") + 1])
            out.mkdir(parents=True)
            label = out.name
            (out / "state.json").write_text(json.dumps({"label": label}))
            worker = {"status": "COMMAND_EXITED", "exit_code": 0 if label == "success" else 124}
            if label == "oom":
                worker = {"status": "RUNNING"}
            (out / "worker-status.json").write_text(json.dumps(worker))

        def snapshot(state):
            label = state["label"]
            result = "success" if label == "success" else "exit-code" if label == "timeout" else oom_result
            return {"properties": {"ActiveState": "active" if label == "success" else "failed",
                                    "SubState": "exited" if label == "success" else "failed",
                                    "Result": result,
                                    "ExecMainStatus": "0" if label == "success" else "124"}}

        def cleanup(args):
            cleanups.append(args.out.name)

        with patch.object(sys, "argv", ["live_resource_controls.py", str(root), "--prefix", "test"]), \
             patch.object(fixture.subprocess, "run", side_effect=launch), \
             patch.object(fixture.guard, "snapshot", side_effect=snapshot), \
             patch.object(fixture.guard, "save_checkpoint"), \
             patch.object(fixture.guard, "cleanup", side_effect=cleanup), \
             contextlib.redirect_stdout(io.StringIO()):
            try:
                fixture.main()
            finally:
                self.assertEqual(cleanups, ["success", "timeout", "oom"])
        return launches

    def test_oom_uses_hard_cap_while_other_controls_keep_soft_threshold(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            launches = self.exercise(root)
            for argv, high in zip(launches, [48, 48, 64]):
                for flag, expected in [("--memory-high", high * 1024**2),
                                       ("--memory-max", 64 * 1024**2),
                                       ("--swap-max", 0), ("--cpu-percent", 100),
                                       ("--tasks-max", 16), ("--runtime-seconds", 30)]:
                    self.assertEqual(int(argv[argv.index(flag) + 1]), expected)
            verdict = json.loads((root / "LIVE-CONTROLS.json").read_text())
            self.assertEqual(verdict["status"], "PASS")
            self.assertEqual([c["expected"] for c in verdict["cases"]], [0, 124, "oom-kill"])

    def test_timeout_is_still_rejected_for_oom_and_cleanup_runs(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            with self.assertRaisesRegex(ValueError, "cgroup OOM did not remain isolated and observable"):
                self.exercise(root, oom_result="timeout")
            self.assertFalse((root / "LIVE-CONTROLS.json").exists())


if __name__ == "__main__":
    unittest.main()
