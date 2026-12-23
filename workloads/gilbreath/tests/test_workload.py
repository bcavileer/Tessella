"""The workload against main's shard-runner contract: run profiles, install and check."""

from __future__ import annotations

import argparse
import shlex
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

WORKLOAD = Path(__file__).resolve().parents[1]
ROOT = WORKLOAD.parents[1]
sys.path.insert(0, str(ROOT / "ops"))
import run as ops  # noqa: E402  (main's ops/run.py)

# Published prime counts (OEIS A006880); a deep-row scan below X has pi(X) - 2 half-gaps.
PI = {10**6: 78_498, 10**9: 50_847_534, 10**12: 37_607_912_018}
# vCPUs and MiB of the instance types the profiles name (AWS instance type specifications).
INSTANCE_TYPES = {
    "c5.large": (2, 4096), "c6i.large": (2, 4096), "m5.large": (2, 8192), "m6i.large": (2, 8192),
    "c5.xlarge": (4, 8192), "c6i.xlarge": (4, 8192),
    "m5.xlarge": (4, 16384), "m6i.xlarge": (4, 16384),
}


def blocks_arguments(command: str) -> tuple[int, int, int, int, list[int]]:
    """(threads, shard count, X, R, checkpoints) of an `OMP_NUM_THREADS=t blocks --shard` command."""
    words = shlex.split(command)
    assert words[0].startswith("OMP_NUM_THREADS="), command
    assert words[1:3] == ["blocks", "--shard"], command
    threads = int(words[0].split("=", 1)[1])
    count, x, rows = int(words[4]), int(words[5]), int(words[6])
    return threads, count, x, rows, [int(value) for value in words[8:]]


def scan_arguments(command: str) -> argparse.Namespace:
    words = shlex.split(command)
    parser = argparse.ArgumentParser()
    for name in ("--x", "--rows", "--half-gaps"):
        parser.add_argument(name, type=int)
    parser.add_argument("--checkpoints")
    parser.add_argument("--output")
    args, _ = parser.parse_known_args(words[2:])
    return args


class ProfileTests(unittest.TestCase):
    def test_profiles_load_and_agree_with_their_commands(self) -> None:
        profiles = sorted((WORKLOAD / "runs").glob("*.json"))
        self.assertIn(WORKLOAD / "runs/rehearsal.json", profiles)
        for path in profiles:
            with self.subTest(profile=path.name):
                profile = ops.load_profile(path)
                self.assertEqual(profile["workload"], "gilbreath")
                threads, count, x, rows, checkpoints = blocks_arguments(profile["command"])
                self.assertEqual(threads, profile["vcpus"])
                self.assertEqual(count, profile["shard_count"])
                p_threads, _, p_x, p_rows, p_checkpoints = blocks_arguments(
                    profile["preflight_command"])
                self.assertEqual((p_threads, p_x, p_rows, p_checkpoints),
                                 (threads, x, rows, checkpoints))
                for key in ("validator", "gate"):
                    scan = scan_arguments(profile[key])
                    self.assertEqual((scan.x, scan.rows), (x, rows), key)
                    self.assertEqual(scan.checkpoints, ",".join(map(str, checkpoints)), key)
                    self.assertEqual(scan.half_gaps, PI[x] - 2, key)
                types = {name: INSTANCE_TYPES[name] for name in profile["instance_types"]}
                self.assertEqual(
                    ops.instance_fit(profile["vcpus"], profile["memory_mib"], types), [])


class InstallTests(unittest.TestCase):
    def test_install_and_known_answer_check(self) -> None:
        if not shutil.which("gcc") or not shutil.which("make"):
            self.skipTest("gcc and make are required")
        with tempfile.TemporaryDirectory() as temp:
            source = Path(temp) / "src"
            shutil.copytree(WORKLOAD, source, ignore=shutil.ignore_patterns("__pycache__"))
            prefix = Path(temp) / "prefix"
            subprocess.run(["make", "-C", str(source), "clean"], check=True, capture_output=True)
            subprocess.run(
                ["make", "-C", str(source), "install", f"PREFIX={prefix}"],
                check=True, capture_output=True, text=True,
            )
            installed = sorted(path.name for path in (prefix / "bin").iterdir())
            self.assertEqual(
                installed,
                sorted(["gil", "gilx", "sumq", "mc", "antidiag", "blocks", "sigma",
                        "deep_rows.py"]),
            )
            result = subprocess.run(
                ["make", "-C", str(source), "check", f"PREFIX={prefix}"],
                capture_output=True, text=True, timeout=600,
            )
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn("all known-answer checks passed", result.stdout)


if __name__ == "__main__":
    unittest.main()
