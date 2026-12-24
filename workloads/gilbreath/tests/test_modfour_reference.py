"""`modfour` against the brute force in `reference.py`, which shares no code with it."""

from __future__ import annotations

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

WORKLOAD = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from reference import mod_four_census, mod_four_correlation  # noqa: E402


def _build(destination: Path) -> Path:
    program = destination / "modfour"
    subprocess.run(
        ["cc", "-O2", "-o", str(program), str(WORKLOAD / "phase-b" / "modfour.c"), "-lm"],
        check=True,
    )
    return program


def _rows(output: str) -> list[tuple[int, ...]]:
    return [
        tuple(int(field) for field in line.split()[1:8])
        for line in output.splitlines()
        if line.startswith("ROW ")
    ]


def _buckets(output: str) -> dict[int, tuple[int, int, int]]:
    out = {}
    for line in output.splitlines():
        if line.startswith("BUCKET "):
            fields = line.split()
            out[int(fields[1])] = (int(fields[2]), int(fields[3]), int(fields[4]))
    return out


class ModFourReferenceTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls._temporary = tempfile.TemporaryDirectory()
        cls.program = _build(Path(cls._temporary.name))

    @classmethod
    def tearDownClass(cls) -> None:
        cls._temporary.cleanup()

    def _run(self, x: int, rows: int, *flags: str) -> str:
        done = subprocess.run(
            [str(self.program), str(x), str(rows), *flags],
            capture_output=True,
            text=True,
            check=True,
        )
        return done.stdout

    def test_rows_match_the_brute_force(self) -> None:
        for x, rows in ((1000, 12), (5000, 40), (20_000, 100)):
            with self.subTest(x=x, rows=rows):
                bits, expected = mod_four_census(x, rows)
                output = self._run(x, rows)
                self.assertIn(f"primes={len(bits)}", output)
                self.assertIn(f"row0 ones={sum(bits)}", output)
                self.assertEqual(_rows(output), [tuple(row) for row in expected])

    def test_buckets_summarize_the_rows(self) -> None:
        output = self._run(20_000, 100)
        rows = _rows(output)
        expected: dict[int, tuple[int, int, int]] = {}
        for _, order, _, _, _, zrun, orun in rows:
            count, zbest, obest = expected.get(order, (0, 0, 0))
            expected[order] = (count + 1, max(zbest, zrun), max(obest, orun))
        self.assertEqual(_buckets(output), expected)

    def test_zero_runs_follow_the_constant_runs_one_row_up(self) -> None:
        """`zrun(r+1) = max(zrun(r), orun(r)) - 1`, the identity the header states: a zero
        run of length L in a row is a constant run of length L+1 in the row above it."""
        rows = _rows(self._run(200_000, 300))
        for (_, _, _, _, _, zrun, orun), (_, _, _, _, _, next_zrun, _) in zip(rows, rows[1:]):
            self.assertEqual(next_zrun, max(zrun, orun) - 1)

    def test_two_point_rows_compare_residues_of_two_primes(self) -> None:
        """Half-gap row 2^m - 1 is zero at column j exactly when the (j+1)-st and
        (j+1+2^m)-st primes agree mod 4 (`halfGap_parity_two_point` in Lean)."""
        from reference import odd_primes_below

        primes = odd_primes_below(20_000)
        bits, _ = mod_four_census(20_000, 1)
        self.assertEqual(bits, [1 if prime % 4 == 3 else 0 for prime in primes])
        for exponent in range(0, 7):
            step = 2**exponent
            _, rows = mod_four_census(20_000, step)
            index, order, ones, width, _, _, _ = rows[step - 1]
            self.assertEqual((index, order), (step - 1, 1))
            direct = [
                bits[column] ^ bits[column + step] for column in range(len(bits) - step)
            ]
            self.assertEqual((ones, width), (sum(direct), len(direct)))

    def test_correlations_match_the_brute_force(self) -> None:
        for x, separations in ((20_000, 24), (100_000, 40)):
            with self.subTest(x=x, separations=separations):
                output = self._run(x, separations, "--corr")
                measured = [
                    tuple(int(field) for field in line.split()[1:4])
                    for line in output.splitlines()
                    if line.startswith("CORR ")
                ]
                self.assertEqual(measured, mod_four_correlation(x, separations))

    def test_correlations_agree_with_the_triangle_at_the_powers_of_two(self) -> None:
        """Row 2^m of the triangle is the two-point row at separation 2^m, so its count of
        ones must be the disagreement count the correlation mode reports there."""
        rows = {row[0] + 1: row for row in _rows(self._run(100_000, 64))}
        correlations = {entry[0]: entry for entry in mod_four_correlation(100_000, 64)}
        for exponent in range(0, 7):
            step = 2**exponent
            self.assertEqual(rows[step][2], correlations[step][1])
            self.assertEqual(rows[step][3], correlations[step][2])


if __name__ == "__main__":
    unittest.main()
