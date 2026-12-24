"""`functional` against the brute force in `reference.py`, which shares no code with it."""

from __future__ import annotations

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

WORKLOAD = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from reference import (  # noqa: E402
    half_gaps,
    odd_primes_below,
    self_determining_functionals,
)


def _build(destination: Path) -> Path:
    program = destination / "functional"
    subprocess.run(
        ["cc", "-O2", "-o", str(program), str(WORKLOAD / "phase-b" / "functional.c"), "-lm"],
        check=True,
    )
    return program


def _survivors(output: str) -> set[tuple[int, ...]]:
    return {
        tuple(int(field) for field in line.split()[2].split(","))
        for line in output.splitlines()
        if line.startswith("SURVIVOR ")
    }


def _width_line(output: str) -> tuple[int, int, int, int]:
    for line in output.splitlines():
        if line.startswith("WIDTH "):
            return tuple(int(field) for field in line.split()[1:5])
    raise AssertionError("no WIDTH line")


class FunctionalReferenceTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls._temporary = tempfile.TemporaryDirectory()
        cls.program = _build(Path(cls._temporary.name))

    @classmethod
    def tearDownClass(cls) -> None:
        cls._temporary.cleanup()

    def _run(self, *arguments: str) -> str:
        completed = subprocess.run(
            [str(self.program), *arguments], capture_output=True, text=True, check=True
        )
        return completed.stdout

    def test_a_constant_row_leaves_every_weight_self_determining(self) -> None:
        """Below a constant row every entry is zero, so F is zero on every row but the
        first and nothing can contradict itself. This is the positive control: a probe that
        reported no survivor here would be measuring nothing."""
        row = [5] * 8
        expected = self_determining_functionals(row, 10, 2, 3)
        self.assertEqual(len(expected), 8)
        output = self._run("0", "10", "2", "3", "--row", ",".join(str(v) for v in row))
        self.assertEqual(_survivors(output), set(expected))

    def test_a_varied_row_leaves_none(self) -> None:
        row = [1, 4, 2, 7, 3, 9, 2, 8, 5, 1, 6, 3, 7, 2, 9, 4]
        self.assertEqual(self_determining_functionals(row, 10, 2, 3), {})
        output = self._run("0", "10", "2", "3", "--row", ",".join(str(v) for v in row))
        self.assertEqual(_survivors(output), set())
        _, candidates, survivors, degenerate = _width_line(output)
        self.assertEqual((candidates, survivors, degenerate), (9, 0, 1))

    def test_the_degenerate_weight_is_counted_and_never_reported(self) -> None:
        """The all-zero weight survives vacuously; it belongs in the count, not the list."""
        output = self._run("0", "10", "3", "4", "--row", "1,4,2,7,3,9,2,8,5,1,6,3")
        _, candidates, _, degenerate = _width_line(output)
        self.assertEqual(candidates, 4**3)
        self.assertEqual(degenerate, 1)

    def test_matches_the_reference_on_the_primes(self) -> None:
        gaps = half_gaps(odd_primes_below(20000))
        for width, modulus in ((1, 2), (2, 3), (3, 2)):
            with self.subTest(width=width, modulus=modulus):
                expected = self_determining_functionals(gaps, 25, width, modulus)
                output = self._run("20000", "25", str(width), str(modulus))
                self.assertEqual(_survivors(output), set(expected))

    def test_matches_the_reference_in_head_mode(self) -> None:
        gaps = half_gaps(odd_primes_below(20000))
        for width, modulus in ((1, 4), (2, 4)):
            with self.subTest(width=width, modulus=modulus):
                expected = self_determining_functionals(
                    gaps, 25, width, modulus, head=True
                )
                output = self._run("20000", "25", str(width), str(modulus), "--head")
                self.assertEqual(_survivors(output), set(expected))

    def test_head_mode_is_the_slack_test(self) -> None:
        """One constraint per row instead of one per column, so a weight lives longer. The
        sliding window kills the best weight in a handful of windows whatever the modulus,
        which is why a sweep with no survivor says little on its own."""
        gaps = half_gaps(odd_primes_below(200000))
        sliding = self_determining_functionals(gaps, 30, 2, 4)
        head = self_determining_functionals(gaps, 30, 2, 4, head=True)
        self.assertEqual(sliding, {})
        self.assertEqual(head, {})

    def test_shuffling_row_zero_keeps_the_same_multiset(self) -> None:
        """The control changes the order of the halved gaps and nothing else, so any
        difference between the two runs is about arithmetic order, not about the values."""
        entries = len(half_gaps(odd_primes_below(20000)))
        plain = self._run("20000", "5", "1", "4")
        shuffled = self._run("20000", "5", "1", "4", "--shuffle", "7")
        self.assertIn(f"entries={entries}", plain)
        self.assertIn(f"entries={entries}", shuffled)
        self.assertIn("shuffled", shuffled)


if __name__ == "__main__":
    unittest.main()
