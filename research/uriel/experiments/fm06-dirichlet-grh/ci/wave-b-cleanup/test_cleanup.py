"""Failure-injection tests for backing-file and ownership invariants."""
import tempfile
import unittest
from pathlib import Path
from cleanup_resources import Cleanup, CleanupError


class FakeSystem:
    def __init__(self, root, *, busy=0, swapoff_rc=0, mount_source="/dev/loop123",
                 keep_loop=False, keep_swap=False):
        self.root = root
        self.mounted = True
        self.active = True
        self.busy = busy
        self.swapoff_rc = swapoff_rc
        self.mount_source = mount_source
        self.keep_loop = keep_loop
        self.keep_swap = keep_swap
        self.commands = []
        self.deleted = []

    def run(self, argv):
        self.commands.append(dict(argv=argv))
        rc = 0
        if argv[0] == "umount":
            if self.busy:
                self.busy -= 1
                rc = 32
            else:
                self.mounted = False
        if argv[0] == "swapoff":
            rc = self.swapoff_rc
            if rc == 0 and not self.keep_swap:
                self.active = False
        return rc, "", ""

    def mount(self, _):
        return dict(source=self.mount_source) if self.mounted else None

    def loops(self, _):
        return ["/dev/loop123"] if self.mounted or self.keep_loop else []

    def swaps(self):
        return [str(self.root / "wave-b.swap")] if self.active else []

    def wait(self, _):
        pass

    def unlink(self, path):
        if path.suffix == ".btrfs":
            assert not self.mounted and not self.keep_loop, "unlink of mounted/attached image"
        else:
            assert not self.active, "unlink of active swap"
        self.deleted.append(path.name)
        path.unlink()


class CleanupPolicyTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        (self.root / "w14d10-imports").mkdir()
        (self.root / "w14d10-imports.btrfs").write_bytes(b"image")
        (self.root / "wave-b.swap").write_bytes(b"swap")

    def execute(self, **kwargs):
        system = FakeSystem(self.root, **kwargs)
        result = Cleanup(self.root, system, attempts=3, delay=0).run()
        self.assertFalse(any(c["argv"][0] in {"kill", "pkill", "killall"}
                             or "-k" in c["argv"] for c in system.commands))
        return result, system

    def test_normal_unmount_and_swap(self):
        result, system = self.execute()
        self.assertEqual(result["status"], "PASS")
        self.assertEqual(set(system.deleted), {"w14d10-imports.btrfs", "wave-b.swap"})

    def test_transient_busy_is_retried(self):
        result, system = self.execute(busy=1)
        self.assertEqual(result["status"], "PASS")
        self.assertEqual(sum(c["argv"][0] == "umount" for c in system.commands), 2)

    def test_persistent_busy_preserves_image_and_still_cleans_swap(self):
        result, system = self.execute(busy=99)
        self.assertEqual(result["status"], "FAIL")
        self.assertTrue((self.root / "w14d10-imports.btrfs").exists())
        self.assertEqual(system.deleted, ["wave-b.swap"])
        self.assertEqual(sum(c["argv"][0] == "umount" for c in system.commands), 3)

    def test_unexpected_mount_is_not_touched(self):
        result, system = self.execute(mount_source="/dev/unrelated")
        self.assertEqual(result["status"], "FAIL")
        self.assertFalse(any(c["argv"][0] == "umount" for c in system.commands))
        self.assertTrue((self.root / "w14d10-imports.btrfs").exists())

    def test_loop_association_after_unmount_preserves_image(self):
        result, _ = self.execute(keep_loop=True)
        self.assertEqual(result["status"], "FAIL")
        self.assertTrue((self.root / "w14d10-imports.btrfs").exists())

    def test_swapoff_failure_preserves_active_swap(self):
        result, system = self.execute(swapoff_rc=16)
        self.assertEqual(result["status"], "FAIL")
        self.assertEqual(system.deleted, ["w14d10-imports.btrfs"])
        self.assertTrue((self.root / "wave-b.swap").exists())

    def test_swapoff_success_without_detachment_still_preserves_swap(self):
        result, _ = self.execute(keep_swap=True)
        self.assertEqual(result["status"], "FAIL")
        self.assertTrue((self.root / "wave-b.swap").exists())

    def test_image_symlink_preserves_target(self):
        image = self.root / "w14d10-imports.btrfs"
        image.unlink()
        target = self.root / "unrelated"
        target.write_bytes(b"do not remove")
        image.symlink_to(target)
        result, system = self.execute()
        self.assertEqual(result["status"], "FAIL")
        self.assertEqual(target.read_bytes(), b"do not remove")
        self.assertFalse(any(c["argv"][0] == "umount" for c in system.commands))

    def test_query_failure_preserves_backing(self):
        system = FakeSystem(self.root)
        def unavailable(_):
            raise CleanupError("query unavailable")
        system.mount = unavailable
        result = Cleanup(self.root, system).run()
        self.assertEqual(result["status"], "FAIL")
        self.assertTrue((self.root / "w14d10-imports.btrfs").exists())
        self.assertFalse((self.root / "wave-b.swap").exists())

    def test_already_clean_is_idempotent(self):
        system = FakeSystem(self.root)
        system.active = system.mounted = False
        (self.root / "w14d10-imports.btrfs").unlink()
        (self.root / "wave-b.swap").unlink()
        result = Cleanup(self.root, system).run()
        self.assertEqual(result["status"], "PASS")
        self.assertEqual(system.deleted, [])


if __name__ == "__main__":
    unittest.main()
