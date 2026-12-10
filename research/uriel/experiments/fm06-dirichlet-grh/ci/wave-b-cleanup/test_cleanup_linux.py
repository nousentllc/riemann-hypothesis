#!/usr/bin/env python3
"""Real, bounded root-only Linux tests; no skipped test is reported as a pass.

The test harness terminates only children it creates. The cleanup helper sends
no signals to mount holders. Fixtures are at most 32 MiB filesystem + 16 MiB swap.
"""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

from cleanup_resources import Cleanup, System


class LinuxCleanupTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="fm06-cleanup-test-", dir=os.environ.get("RUNNER_TEMP"))
        self.root = Path(self.tmp.name)
        self.mountpoint = self.root / "w14d10-imports"
        self.image = self.root / "w14d10-imports.btrfs"
        self.swap = self.root / "wave-b.swap"
        self.holders = []
        self.mountpoint.mkdir()
        # Content is ext4; the production filename is intentionally unchanged.
        # EBUSY and loop detachment are VFS mechanisms independent of btrfs.
        with self.image.open("wb") as f:
            f.truncate(32 * 1024 * 1024)
        self.command(["mkfs.ext4", "-q", "-F", str(self.image)])
        self.command(["mount", "-o", "loop", str(self.image), str(self.mountpoint)])
        (self.mountpoint / "receipt-test.txt").write_text("verified fixture content\n")

    def command(self, argv):
        return subprocess.run(argv, check=True, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, timeout=20)

    def tearDown(self):
        # Test-owned processes only, including on an assertion failure.
        for child in self.holders:
            if child.poll() is None:
                child.terminate()
            child.wait(timeout=5)
            child.stdout.close()
        system = System(self.root, 5)
        if system.mount(self.mountpoint):
            self.command(["umount", "--", str(self.mountpoint)])
        if str(self.swap) in system.swaps():
            self.command(["swapoff", "--", str(self.swap)])
        if self.image.exists() and system.loops(self.image):
            raise RuntimeError("test fixture loop remains attached; do not delete backing")
        self.tmp.cleanup()

    def helper(self):
        receipt = self.root / "cleanup.json"
        helper = Path(__file__).with_name("cleanup_resources.py")
        p = subprocess.run([sys.executable, str(helper), "--resource-root", str(self.root),
                            "--receipt", str(receipt), "--attempts", "2", "--delay", "0.1",
                            "--command-timeout", "5"], text=True, capture_output=True, timeout=45)
        self.assertTrue(receipt.exists(), p.stderr)
        result = json.loads(receipt.read_text())
        print(json.dumps(dict(test=self.id(), returncode=p.returncode, receipt=result)), flush=True)
        return p, result

    def hold_mount(self):
        child = subprocess.Popen([sys.executable, "-c",
                                   "import time; print('ready', flush=True); time.sleep(40)"],
                                  cwd=self.mountpoint, stdout=subprocess.PIPE, text=True)
        self.holders.append(child)
        self.assertEqual(child.stdout.readline().strip(), "ready")
        return child

    def test_normal_unmount(self):
        p, result = self.helper()
        self.assertEqual(p.returncode, 0, result)
        self.assertEqual(result["status"], "PASS")
        self.assertFalse(self.image.exists())

    def test_busy_holder_preserves_image_and_leaves_holder_alive(self):
        holder = self.hold_mount()
        p, result = self.helper()
        self.assertNotEqual(p.returncode, 0)
        self.assertEqual(result["status"], "FAIL")
        self.assertTrue(self.image.exists())
        self.assertIsNone(holder.poll())
        self.assertIsNotNone(System(self.root, 5).mount(self.mountpoint))
        self.assertEqual((self.mountpoint / "receipt-test.txt").read_text(), "verified fixture content\n")
        diagnostics = [entry for entry in result["commands"] if entry["argv"][0] == "fuser"]
        self.assertEqual(len(diagnostics), 1)
        self.assertEqual(diagnostics[0]["exit_code"], 0, diagnostics[0])
        diagnostic_text = diagnostics[0]["stdout"] + diagnostics[0]["stderr"]
        self.assertRegex(diagnostic_text, rf"(?<!\d){holder.pid}(?!\d)")
        holder.terminate()  # The harness owns this PID; the helper never signals it.
        holder.wait(timeout=5)
        p, result = self.helper()
        self.assertEqual(p.returncode, 0, result)
        self.assertFalse(self.image.exists())

    def test_active_swap_guard(self):
        # A real swap area plus an injected swapoff failure exercises preservation
        # against the live kernel's active state without inducing memory pressure.
        self.command(["dd", "if=/dev/zero", f"of={self.swap}", "bs=1M", "count=16", "status=none"])
        self.swap.chmod(0o600)
        self.command(["mkswap", str(self.swap)])
        self.command(["swapon", str(self.swap)])

        class FailingSwapoff(System):
            def run(inner, argv):
                if argv[0] == "swapoff":
                    inner.commands.append(dict(argv=argv, exit_code=16, injected_failure=True))
                    return 16, "", "injected swapoff failure"
                return super().run(argv)

        result = Cleanup(self.root, FailingSwapoff(self.root, 5), attempts=2, delay=0.1).run()
        self.assertEqual(result["status"], "FAIL")
        self.assertTrue(self.swap.exists())
        self.assertIn(str(self.swap), System(self.root, 5).swaps())
        print(json.dumps(dict(test=self.id(), failure_injection=result)), flush=True)
        p, result = self.helper()
        self.assertEqual(p.returncode, 0, result)
        self.assertFalse(self.swap.exists())


if __name__ == "__main__":
    required = ["mount", "umount", "findmnt", "losetup", "swapon", "swapoff", "sync", "fuser", "mkfs.ext4", "mkswap", "dd"]
    missing = [cmd for cmd in required if not shutil.which(cmd)]
    if os.geteuid() != 0 or missing:
        raise SystemExit(f"Linux integration tests NOT RUN: require root and {required}; missing={missing}")
    unittest.main(verbosity=2)
