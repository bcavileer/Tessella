from __future__ import annotations

import contextlib
import io
import os
import sys
import tempfile
import unittest
from pathlib import Path

WORKLOAD = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(WORKLOAD / "phase-b"))

import antidiag_report
from reference import antidiagonal_enumeration, antidiagonal_records, antidiagonal_stats, sigma
import sigma_report


class AntidiagonalReferenceTests(unittest.TestCase):
    def test_exact_enumeration_checks_the_full_next_gap_set(self) -> None:
        records = antidiagonal_enumeration(41)
        self.assertEqual(len(records), 10)
        self.assertTrue(all(record[-1] for record in records))

        # These full antidiagonals are complete even though their three-row truncations fail.
        self.assertEqual(
            records[7],
            (7, 29, 5, 0, (0, 1, 2, 3, 4, 5, 6), True),
        )
        self.assertEqual(
            records[9],
            (9, 37, 8, 2, tuple(range(10)), True),
        )
        truncated = antidiagonal_records(41, rows=3)
        self.assertEqual(
            truncated[7],
            (7, 29, (3, 1, 0), 4, -1, True, 4),
        )
        self.assertEqual(
            truncated[9],
            (9, 37, (3, 2, 0), 5, -1, True, 5),
        )
        self.assertEqual(
            [(record[0], record[4]) for record in records if not record[-1]],
            [],
        )

    def test_truncated_statistics_match_the_report_fields_and_task_boundaries(self) -> None:
        cp, total, verdict = antidiagonal_stats(41, rows=3, task_count=3)
        self.assertEqual(total, (10, 2, 29, -1, 29, 1, 1))
        self.assertEqual(verdict, "VERDICT some antidiagonals undecided")
        self.assertEqual(cp, [
            (14, 4, 0, 1, 0, 1, 11, 4, 11),
            (28, 7, 0, 1, 0, 0, 17, 3, 17),
            (41, 10, 2, 1, 1, -1, 29, 5, 37),
        ])

        # A prime exactly on a task boundary belongs to the task on its right.
        cp_at_prime_boundary, _, _ = antidiagonal_stats(51, rows=3, task_count=3)
        self.assertEqual(cp_at_prime_boundary[0][0:2], (17, 4))

    def test_verdict_distinguishes_an_insufficient_row_count(self) -> None:
        _, total, verdict = antidiagonal_stats(41, rows=1, task_count=3)
        self.assertGreater(total[5], 1)
        self.assertEqual(verdict, "VERDICT truncation not valid: raise K")

    def test_sigma_matches_small_exact_values(self) -> None:
        self.assertEqual(
            [sigma(n) for n in range(1, 10)],
            [1, 1, 4, 3, 4, 3, 4, 5, 9],
        )

    def test_sigma_pick_validator_and_gate_reject_incomplete_or_wrong_picks(self) -> None:
        n_values = [1, 2]
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            first = root / "first.out"
            second = root / "second.out"
            first.write_text("# pick=0 n=1 list=1,2\nn 1 sigma 1 sigma/n 1.00000 bitRowsFrom -1 onesInBitPart 0\n")
            second.write_text("# pick=1 n=2 list=1,2\nn 2 sigma 1 sigma/n 0.50000 bitRowsFrom 0 onesInBitPart 0\n")
            self.assertEqual(sigma_report.read_pick(first, n_values), (0, 1, 1))
            self.assertEqual(sigma_report.read_pick(second, n_values), (1, 2, 1))

            output = root / "sigma.txt"
            args = [
                "sigma-gate", "--n", "1,2", "--known", "1=1",
                "--output", str(output), str(second), str(first),
            ]
            original_argv = sys.argv
            try:
                sys.argv = args
                self.assertEqual(sigma_report.gate_main(), 0)
            finally:
                sys.argv = original_argv
            self.assertEqual(output.read_text(), "n 1 sigma 1\nn 2 sigma 1\n")

            with self.assertRaisesRegex(ValueError, "n list does not match"):
                sigma_report.read_pick(first, [1, 3])
            with self.assertRaisesRegex(ValueError, "exactly a header"):
                extra_line = root / "extra.out"
                extra_line.write_text(first.read_text() + "unexpected\n")
                sigma_report.read_pick(extra_line, n_values)
            for content, reason in (
                (
                    "# pick=1 n=2 list=1,2\n"
                    "n 2 sigma 1 sigma/n 0.50000 bitRowsFrom 0 onesInBitPart 2\n",
                    "onesInBitPart exceeds sigma",
                ),
                (
                    "# pick=1 n=2 list=1,2\n"
                    "n 2 sigma 1 sigma/n 0.60000 bitRowsFrom 0 onesInBitPart 0\n",
                    "sigma/n does not agree",
                ),
                (
                    "# pick=1 n=2 list=1,2\n"
                    "n 2 sigma 1 sigma/n 0.50000 bitRowsFrom 2 onesInBitPart 0\n",
                    "bitRowsFrom is outside",
                ),
            ):
                malformed = root / "contradictory.out"
                malformed.write_text(content)
                with self.assertRaisesRegex(ValueError, reason):
                    sigma_report.read_pick(malformed, n_values)
                if reason == "onesInBitPart exceeds sigma":
                    original_argv = sys.argv
                    try:
                        sys.argv = [
                            "sigma-gate", "--n", "1,2", "--known", "1=1",
                            "--output", str(output), str(first), str(malformed),
                        ]
                        with contextlib.redirect_stderr(io.StringIO()):
                            self.assertEqual(sigma_report.gate_main(), 1)
                    finally:
                        sys.argv = original_argv

            for bad_args in (
                ["sigma-gate", "--n", "1,2", "--known", "1=1", "--output", str(output), str(first)],
                ["sigma-gate", "--n", "1,2", "--known", "1=1", "--output", str(output),
                 str(first), str(first)],
                ["sigma-gate", "--n", "1,2", "--known", "2=0", "--output", str(output),
                 str(first), str(second)],
            ):
                original_argv = sys.argv
                try:
                    sys.argv = bad_args
                    with contextlib.redirect_stderr(io.StringIO()):
                        self.assertEqual(sigma_report.gate_main(), 1)
                finally:
                    sys.argv = original_argv

    def test_antidiag_validator_rejects_more_checks_than_odd_endpoints(self) -> None:
        with tempfile.TemporaryDirectory() as temp:
            shard = Path(temp) / "impossible.out"
            stats = "2 0 0 1 5 0 -1 0 0"
            shard.write_text(
                "# shard=5 shards=6 X=6 K=1 lo=5 hi=6\n"
                f"TASK 5 6 {stats}\nSHARD_END {stats}\n"
            )
            with self.assertRaisesRegex(ValueError, "exceeds 1 odd endpoints"):
                antidiag_report.read_shard(shard, x=6, k=1)

    def test_antidiag_shard_expands_lookback_until_k_preceding_primes(self) -> None:
        import subprocess

        source = WORKLOAD / "phase-b/antidiag.c"
        with tempfile.TemporaryDirectory() as temp:
            binary = Path(temp) / "antidiag"
            subprocess.run(
                [
                    "gcc", "-O2", "-fopenmp", "-DDELTA=40", str(source),
                    "-o", str(binary), "-lm",
                ],
                check=True, capture_output=True, text=True,
            )
            # The initial 40-number lookback has fewer than K=10 preceding primes here.
            result = subprocess.run(
                [str(binary), "--shard", "1", "2", "1000", "10", "1"],
                capture_output=True, text=True, env=os.environ | {"OMP_NUM_THREADS": "1"},
                timeout=30,
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            shard = Path(temp) / "shard.out"
            shard.write_text(result.stdout, encoding="utf-8")
            self.assertGreater(antidiag_report.read_shard(shard, x=1000, k=10).tasks[0][1].checked, 0)


if __name__ == "__main__":
    unittest.main()
