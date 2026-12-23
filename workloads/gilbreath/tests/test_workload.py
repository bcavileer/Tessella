"""The workload against main's shard-runner contract: run profiles, install and check."""

from __future__ import annotations

import argparse
import contextlib
import io
import shlex
import shutil
import subprocess
import sys
import tempfile
import unittest
from collections.abc import Callable
from pathlib import Path

WORKLOAD = Path(__file__).resolve().parents[1]
ROOT = WORKLOAD.parents[1]
sys.path.insert(0, str(ROOT / "ops"))
sys.path.insert(0, str(WORKLOAD / "phase-b"))
import antidiag_report  # noqa: E402
import deep_rows  # noqa: E402
import run as ops  # noqa: E402  (main's ops/run.py)
import sigma_report  # noqa: E402
import verify_run  # noqa: E402  (main's ops/verify_run.py)
from reference import sigma

# Published prime counts (OEIS A006880); a deep-row scan below X has pi(X) - 2 half-gaps.
PI = {10**6: 78_498, 10**9: 50_847_534, 10**12: 37_607_912_018}
PI.update({10**10: 455_052_511, 10**13: 346_065_536_839})
# vCPUs and MiB of the instance types the profiles name (AWS instance type specifications).
INSTANCE_TYPES = {
    "c5.large": (2, 4096), "c6i.large": (2, 4096), "m5.large": (2, 8192), "m6i.large": (2, 8192),
    "c5.xlarge": (4, 8192), "c6i.xlarge": (4, 8192),
    "m5.xlarge": (4, 16384), "m6i.xlarge": (4, 16384),
    "c5.4xlarge": (16, 32768), "c6i.4xlarge": (16, 32768),
    "m5.4xlarge": (16, 65536), "m6i.4xlarge": (16, 65536),
}
# Regression known answers for sigma profiles, too large for reference.sigma. They come from
# the earlier single-threaded build of sigma.c, run on a WSL2 laptop, not from the definition:
# they check the parallel bitset code at a scale where 16 threads split real work.
SIGMA_REGRESSION = {2_000_000: 1_000_323, 4_000_000: 1_997_790}
# Largest n whose sigma the profile test recomputes from the definition.
SIGMA_REFERENCE_MAX = 1_000
# The argument parser of each program a validator or gate may run. A profile naming any other
# program fails, so a new gate must register its own parser here.
PARSERS: dict[str, Callable[[], argparse.ArgumentParser]] = {
    "deep_rows.py": deep_rows.build_parser,
    "antidiag-validate": antidiag_report.validator_parser,
    "antidiag-gate": antidiag_report.gate_parser,
    "sigma-validate": sigma_report.validator_parser,
    "sigma-gate": sigma_report.gate_parser,
}


def blocks_arguments(command: str) -> tuple[int, int, int, int, list[int]]:
    """(threads, shard count, X, R, checkpoints) of an `OMP_NUM_THREADS=t blocks --shard` command."""
    words = shlex.split(command)
    assert words[0].startswith("OMP_NUM_THREADS="), command
    assert words[1:3] == ["blocks", "--shard"], command
    threads = int(words[0].split("=", 1)[1])
    count, x, rows = int(words[4]), int(words[5]), int(words[6])
    return threads, count, x, rows, [int(value) for value in words[8:]]


def antidiag_arguments(command: str) -> tuple[int, int, int, int, int]:
    """(threads, shards, X, K, tasks) of an antidiag shard command."""
    words = shlex.split(command)
    assert words[0].startswith("OMP_NUM_THREADS="), command
    assert words[1:4] == ["antidiag", "--shard", "{shard_id}"], command
    return (
        int(words[0].split("=", 1)[1]), int(words[4]), int(words[5]),
        int(words[6]), int(words[7]),
    )


def sigma_arguments(command: str) -> tuple[int, tuple[int, ...]]:
    """(threads, n list) of a sigma pick command."""
    words = shlex.split(command)
    assert words[0].startswith("OMP_NUM_THREADS="), command
    assert words[1:4] == ["sigma", "--pick", "{shard_id}"], command
    return int(words[0].split("=", 1)[1]), tuple(map(int, words[4].split(",")))


def parse_with_program_parser(argv: list[str]) -> argparse.Namespace:
    """Parse argv with its program's own parser, which marks the required arguments."""
    program = Path(argv[0]).name
    if program not in PARSERS:
        raise AssertionError(f"no registered argument parser for {program!r}")
    stderr = io.StringIO()
    try:
        with contextlib.redirect_stderr(stderr):
            return PARSERS[program]().parse_args(argv[1:])
    except SystemExit:
        raise AssertionError(f"{shlex.join(argv)}: {stderr.getvalue().strip()}") from None


def gate_arguments(gate: str, shard_count: int) -> argparse.Namespace:
    """The gate's arguments, expanded as the audit expands them for a full run."""
    outputs = [Path(f"shard-{shard:05d}.out") for shard in range(shard_count)]
    return parse_with_program_parser(
        verify_run.gate_argv(gate, outputs, Path("result")))


def validator_arguments(validator: str) -> argparse.Namespace:
    return parse_with_program_parser(shlex.split(validator))


class ProfileTests(unittest.TestCase):
    def test_profiles_load_and_agree_with_their_commands(self) -> None:
        profiles = sorted((WORKLOAD / "runs").glob("*.json"))
        self.assertIn(WORKLOAD / "runs/rehearsal.json", profiles)
        for path in profiles:
            with self.subTest(profile=path.name):
                profile = ops.load_profile(path)
                self.assertEqual(profile["workload"], "gilbreath")
                self.assertEqual(profile["capacity_type"], "SPOT")
                command = shlex.split(profile["command"])
                program = command[1]
                if program == "blocks":
                    threads, count, x, rows, checkpoints = blocks_arguments(profile["command"])
                    self.assertEqual(threads, profile["vcpus"])
                    self.assertEqual(count, profile["shard_count"])
                    p_threads, _, p_x, p_rows, p_checkpoints = blocks_arguments(
                        profile["preflight_command"])
                    self.assertEqual((p_threads, p_x, p_rows, p_checkpoints),
                                     (threads, x, rows, checkpoints))
                    gate = gate_arguments(profile["gate"], count)
                    validator = validator_arguments(profile["validator"])
                    self.assertEqual(gate.command, "merge-shards")
                    self.assertEqual(validator.command, "validate-shard")
                    self.assertEqual(len(gate.shards), count)
                    for key, scan in (("validator", validator), ("gate", gate)):
                        self.assertEqual((scan.x, scan.rows), (x, rows), key)
                        self.assertEqual(scan.checkpoints, tuple(checkpoints), key)
                        self.assertEqual(scan.half_gaps, PI[x] - 2, key)
                    self.assertEqual(gate.output, Path("result/merged.txt"))
                elif program == "antidiag":
                    threads, count, x, k, _ = antidiag_arguments(profile["command"])
                    self.assertEqual(threads, profile["vcpus"])
                    self.assertEqual(count, profile["shard_count"])
                    pre_threads, pre_count, pre_x, pre_k, _ = antidiag_arguments(
                        profile["preflight_command"])
                    self.assertEqual((pre_threads, pre_x, pre_k), (threads, x, k))
                    self.assertGreater(pre_count, count)
                    validator = validator_arguments(profile["validator"])
                    gate = parse_with_program_parser(
                        verify_run.gate_argv(profile["gate"], [
                            Path(f"shard-{shard:05d}.out") for shard in range(count)
                        ], Path("result")))
                    self.assertEqual((validator.x, validator.k), (x, k))
                    self.assertEqual((gate.x, gate.k, gate.shards), (x, k, count))
                    self.assertEqual(gate.expected_checked, PI[x] - 2)
                    self.assertEqual(len(gate.inputs), count)
                    self.assertEqual(gate.output, Path("result/merged.txt"))
                elif program == "sigma":
                    threads, ns = sigma_arguments(profile["command"])
                    self.assertEqual(threads, profile["vcpus"])
                    self.assertEqual(len(ns), profile["shard_count"])
                    self.assertEqual(sigma_arguments(profile["preflight_command"]), (threads, ns))
                    validator = validator_arguments(profile["validator"])
                    gate = parse_with_program_parser(
                        verify_run.gate_argv(profile["gate"], [
                            Path(f"shard-{shard:05d}.out")
                            for shard in range(profile["shard_count"])
                        ], Path("result")))
                    self.assertEqual(tuple(validator.n), ns)
                    self.assertEqual(tuple(gate.n), ns)
                    self.assertEqual(len(gate.inputs), len(ns))
                    known = dict(gate.known)
                    self.assertEqual(len(known), len(gate.known))
                    self.assertTrue(
                        any(n <= SIGMA_REFERENCE_MAX for n in known),
                        "at least one known answer must come from the definition")
                    for known_n, known_sigma in known.items():
                        self.assertIn(known_n, ns)
                        expected = (sigma(known_n) if known_n <= SIGMA_REFERENCE_MAX
                                    else SIGMA_REGRESSION[known_n])
                        self.assertEqual(known_sigma, expected, known_n)
                    self.assertEqual(gate.output, Path("result/sigma.txt"))
                else:
                    self.fail(f"unrecognized profile command: {profile['command']}")
                types = {name: INSTANCE_TYPES[name] for name in profile["instance_types"]}
                self.assertEqual(
                    ops.instance_fit(profile["vcpus"], profile["memory_mib"], types), [])

    def test_gate_check_rejects_missing_misspelled_and_unregistered_arguments(self) -> None:
        good = ("deep_rows.py merge-shards --x 1000000 --rows 8 --checkpoints 1000000 "
                "--half-gaps 78496 --output {result_dir}/merged.txt {outs}")
        self.assertEqual(gate_arguments(good, 2).command, "merge-shards")
        bad = {
            "missing --output": good.replace(" --output {result_dir}/merged.txt", ""),
            "missing --x": good.replace("--x 1000000 ", ""),
            "misspelled --rows": good.replace("--rows", "--rwos"),
            "unregistered program": good.replace("deep_rows.py", "other-gate"),
            "antidiagonal gate missing --expected-checked":
                "antidiag-gate --x 41 --k 3 --shards 2 --output {result_dir}/merged.txt {outs}",
            "sigma gate missing --known":
                "sigma-gate --n 1000,50847532 --output {result_dir}/sigma.txt {outs}",
        }
        for label, gate in bad.items():
            with self.subTest(label), self.assertRaises(AssertionError):
                gate_arguments(gate, 2)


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
                        "deep_rows.py", "antidiag-validate", "antidiag-gate", "antidiag_report.py",
                        "sigma-validate", "sigma-gate", "sigma_report.py"]),
            )
            result = subprocess.run(
                ["make", "-C", str(source), "check", f"PREFIX={prefix}"],
                capture_output=True, text=True, timeout=600,
            )
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn("all known-answer checks passed", result.stdout)


if __name__ == "__main__":
    unittest.main()
