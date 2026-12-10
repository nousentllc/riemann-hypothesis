#!/usr/bin/env python3
"""Bounded cleanup of this study's loop image and swap; failure preserves backing.

Run as root on a disposable Linux runner after proof/resource receipts are saved.
No force/lazy unmount, process signals, broad cleanup, or ignored final failure.
"""
import argparse
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import time


class CleanupError(RuntimeError):
    pass


class System:
    def __init__(self, root, timeout):
        self.root = root
        self.timeout = timeout
        self.commands = []

    def run(self, argv):
        start = time.monotonic()
        try:
            p = subprocess.run(argv, cwd=self.root, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                               timeout=self.timeout, check=False)
            rc, out, err = p.returncode, p.stdout, p.stderr
        except subprocess.TimeoutExpired as exc:
            rc, out, err = 124, exc.stdout or b"", exc.stderr or b""
            out = out.decode(errors="replace") if isinstance(out, bytes) else out
            err = err.decode(errors="replace") if isinstance(err, bytes) else err
            err += "\ncleanup command timed out"
        except OSError as exc:
            rc, out, err = 127, "", str(exc)
        self.commands.append(dict(argv=list(argv), exit_code=rc,
                                  elapsed_seconds=round(time.monotonic()-start, 3),
                                  stdout=out, stderr=err))
        return rc, out, err

    def mount(self, mountpoint):
        rc, out, err = self.run(["findmnt", "--json", "--mountpoint", str(mountpoint),
                                 "--output", "TARGET,SOURCE,FSTYPE"])
        if rc == 1 and not out.strip() and not err.strip():
            return None
        if rc:
            raise CleanupError(f"cannot inspect mount: exit {rc}: {err}")
        mounts = json.loads(out).get("filesystems", [])
        if len(mounts) != 1 or mounts[0]["target"] != str(mountpoint):
            raise CleanupError("unexpected mount query result")
        return mounts[0]

    def loops(self, image):
        rc, out, err = self.run(["losetup", "--json", "--associated", str(image),
                                 "--output", "NAME,BACK-FILE"])
        if rc:
            raise CleanupError(f"cannot inspect loop associations: exit {rc}: {err}")
        loops = json.loads(out).get("loopdevices", []) or []
        for loop in loops:
            if loop.get("back-file") != str(image):
                raise CleanupError("loop backing identity differs from expected image")
        return [x["name"] for x in loops]

    def swaps(self):
        rc, out, err = self.run(["swapon", "--show=NAME", "--raw", "--noheadings"])
        if rc:
            raise CleanupError(f"cannot inspect active swap: exit {rc}: {err}")
        # util-linux swapon has no JSON flag on Ubuntu 24.04. Raw output
        # escapes unsafe filename bytes as \\xHH; NAME is the only column.
        return [re.sub(r"\\x([0-9a-fA-F]{2})", lambda m: chr(int(m[1], 16)), line)
                for line in out.splitlines() if line]

    def wait(self, delay):
        time.sleep(delay)

    def unlink(self, path):
        path.unlink()


class Cleanup:
    def __init__(self, root, system, attempts=3, delay=1):
        self.root = Path(root)
        self.system = system
        self.attempts = attempts
        self.delay = delay
        self.mountpoint = self.root / "w14d10-imports"
        self.image = self.root / "w14d10-imports.btrfs"
        self.swap = self.root / "wave-b.swap"
        self.errors = []
        self.outcomes = {}

    @staticmethod
    def require_type(path, kind):
        try:
            mode = path.lstat().st_mode
        except FileNotFoundError:
            return False
        test = stat.S_ISDIR if kind == "directory" else stat.S_ISREG
        if not test(mode):
            raise CleanupError(f"refusing unexpected {kind} type or symlink: {path}")
        return True

    def cleanup_mount(self):
        self.require_type(self.mountpoint, "directory")
        image_exists = self.require_type(self.image, "file")
        mounted = self.system.mount(self.mountpoint)
        if mounted:
            if not image_exists:
                raise CleanupError("mounted import filesystem has no expected backing image")
            source = mounted["source"].split("[", 1)[0]
            if source not in self.system.loops(self.image):
                raise CleanupError("refusing unmount: source is not the study's backing loop")
            rc, _, _ = self.system.run(["sync", "-f", str(self.mountpoint)])
            if rc:
                self.errors.append(f"filesystem sync failed: exit {rc}")
            for attempt in range(self.attempts):
                self.system.run(["umount", "--", str(self.mountpoint)])
                mounted = self.system.mount(self.mountpoint)
                if not mounted:
                    break
                if attempt + 1 < self.attempts:
                    self.system.wait(self.delay)
            if mounted:
                # Diagnostic only: do not kill either known or unknown holders.
                # psmisc fuser treats `--` inconsistently here; the validated
                # absolute mount path cannot be parsed as an option.
                self.system.run(["fuser", "-vm", str(self.mountpoint)])
                raise CleanupError("ordinary unmount failed; backing image preserved")
        if image_exists:
            loops = self.system.loops(self.image)
            for attempt in range(self.attempts - 1):
                if not loops:
                    break
                self.system.wait(self.delay)
                loops = self.system.loops(self.image)
            if loops:
                raise CleanupError("loop association still exists; backing image preserved")
            # Final mount check immediately before deletion also covers a remount.
            if self.system.mount(self.mountpoint):
                raise CleanupError("mount reappeared; backing image preserved")
            self.require_type(self.image, "file")
            self.system.unlink(self.image)
            self.outcomes["image"] = "removed_after_detachment"
        else:
            self.outcomes["image"] = "already_absent"
        self.outcomes["mount"] = "unmounted_or_absent"

    def cleanup_swap(self):
        exists = self.require_type(self.swap, "file")
        active = self.system.swaps()
        if str(self.swap) in active:
            if not exists:
                raise CleanupError("expected swap is active but its backing path is absent")
            rc, _, _ = self.system.run(["swapoff", "--", str(self.swap)])
            if rc:
                raise CleanupError(f"swapoff failed (exit {rc}); swap backing preserved")
        # Read again even after a successful command; exit code alone is not enough.
        if str(self.swap) in self.system.swaps():
            raise CleanupError("swap remains active; swap backing preserved")
        if exists:
            self.require_type(self.swap, "file")
            self.system.unlink(self.swap)
            self.outcomes["swap"] = "removed_after_inactive_confirmation"
        else:
            self.outcomes["swap"] = "already_absent"

    def run(self):
        # An import failure must not skip the independently safe swap cleanup.
        for name, operation in (("mount", self.cleanup_mount), ("swap", self.cleanup_swap)):
            try:
                operation()
            except (CleanupError, OSError, ValueError, KeyError, TypeError) as exc:
                self.errors.append(f"{name}: {exc}")
                self.outcomes[name] = "failed_preserving_backing"
        return dict(schema_version=1, status="FAIL" if self.errors else "PASS",
                    resource_root=str(self.root), outcomes=self.outcomes,
                    errors=self.errors, commands=self.system.commands,
                    holder_processes_signalled=False, force_or_lazy_unmount_used=False,
                    command_timeouts_terminate_only_own_subprocess=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--resource-root", required=True, type=Path)
    parser.add_argument("--receipt", required=True, type=Path)
    parser.add_argument("--attempts", type=int, default=3)
    parser.add_argument("--delay", type=float, default=1)
    parser.add_argument("--command-timeout", type=float, default=15)
    args = parser.parse_args()
    root = args.resource_root.absolute()
    receipt = args.receipt.absolute()
    if root != root.resolve() or not root.is_dir() or root == Path("/"):
        parser.error("resource root must be a real absolute directory without symlinks")
    if not 1 <= args.attempts <= 5 or not 0 <= args.delay <= 5 or not 1 <= args.command_timeout <= 30:
        parser.error("attempts must be 1..5, delay 0..5 s, timeout 1..30 s")
    if receipt != receipt.resolve() or receipt.is_relative_to(root / "w14d10-imports"):
        parser.error("receipt must not use symlinks or lie inside the import mount")
    if os.geteuid() != 0:
        parser.error("run this bounded cleanup with sudo on the disposable Linux runner")
    system = System(root, args.command_timeout)
    result = Cleanup(root, system, args.attempts, args.delay).run()
    receipt.parent.mkdir(parents=True, exist_ok=True)
    temporary = receipt.with_name(receipt.name + ".tmp")
    temporary.write_text(json.dumps(result, indent=2) + "\n")
    temporary.replace(receipt)
    print(json.dumps({"status": result["status"], "receipt": str(receipt), "errors": result["errors"]}))
    return 0 if result["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
