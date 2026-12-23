from __future__ import annotations

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from reference import brute_force_records, parse_records


WORKLOAD = Path(__file__).resolve().parents[1]
SCRIPT = WORKLOAD / "phase-b/deep_rows.py"
SOURCE = WORKLOAD / "phase-b/blocks.c"
# The scan parameters of the shard tests, as `deep_rows.py` takes them.
TINY_SCAN = ["--x", "1000000", "--rows", "16", "--checkpoints", "1000,10000,100000,1000000"]


class DeepRowsTests(unittest.TestCase):
    def test_empty_and_exact_window_cutoffs(self) -> None:
        if not shutil.which("gcc"):
            self.skipTest("gcc is required for the scanner integration test")
        x, rows = 41, 2
        checkpoints = [3, 5, 7, 37, 41]
        expected_cp, expected_windows, expected_rows = brute_force_records(
            x, rows, checkpoints,
        )
        self.assertEqual(
            [(record[1], record[2]) for record in expected_cp],
            [(-1, 0), (0, 0), (1, 1), (9, 3), (10, 3)],
        )
        self.assertEqual(
            [record[2] for record in expected_windows],
            [0, 0, 0, 0, 1],
        )

        with tempfile.TemporaryDirectory() as temp:
            binary = Path(temp) / "blocks"
            subprocess.run(
                ["gcc", "-O2", "-fopenmp", str(SOURCE), "-o", str(binary), "-lm"],
                check=True,
                capture_output=True,
                text=True,
            )
            for threads in ("1", "4"):
                result = subprocess.run(
                    [str(binary), str(x), str(rows), "64", *(str(cp) for cp in checkpoints)],
                    check=True,
                    capture_output=True,
                    text=True,
                    env=os.environ | {"OMP_NUM_THREADS": threads},
                    timeout=30,
                )
                self.assertEqual(parse_records(result.stdout, "CP"), expected_cp)
                self.assertEqual(parse_records(result.stdout, "N"), expected_windows)
                self.assertEqual(parse_records(result.stdout, "ROW"), expected_rows)

    def test_checkpoint_window_counts_match_brute_force_across_boundaries(self) -> None:
        if not shutil.which("gcc"):
            self.skipTest("gcc is required for the scanner integration test")
        with tempfile.TemporaryDirectory() as temp:
            binary = Path(temp) / "blocks"
            subprocess.run(
                ["gcc", "-O2", "-fopenmp", str(SOURCE), "-o", str(binary), "-lm"],
                check=True,
                capture_output=True,
                text=True,
            )
            x, rows = 100_000, 60
            checkpoints = [500, 520, 540, 560, 600, 1_000, 5_000, 20_000, 50_000, x]
            expected_cp, expected_windows, expected_rows = brute_force_records(
                x, rows, checkpoints,
            )
            args = [str(x), str(rows), "16384", *(str(cp) for cp in checkpoints)]
            for threads, width in (("1", "16384"), ("4", "64"), ("2", "512")):
                args[2] = width
                result = subprocess.run(
                    [str(binary), *args],
                    check=True,
                    capture_output=True,
                    text=True,
                    env=os.environ | {"OMP_NUM_THREADS": threads},
                    timeout=30,
                )
                self.assertEqual(parse_records(result.stdout, "CP"), expected_cp)
                self.assertEqual(parse_records(result.stdout, "N"), expected_windows)
                self.assertEqual(parse_records(result.stdout, "ROW"), expected_rows)

    def test_shards_merge_to_single_scan_across_thread_counts(self) -> None:
        if not shutil.which("gcc"):
            self.skipTest("gcc is required for the scanner integration test")
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            binary = root / "blocks"
            subprocess.run(
                [
                    "gcc", "-O2", "-fopenmp", str(SOURCE),
                    "-o", str(binary), "-lm",
                ],
                check=True,
                capture_output=True,
                text=True,
            )
            args = ["1000000", "16", "16384", "1000", "10000", "100000", "1000000"]
            expected_cp, expected_windows, expected_rows = brute_force_records(
                1_000_000, 16, [1_000, 10_000, 100_000, 1_000_000],
            )
            canonical_records = None
            for threads in ("1", "2"):
                env = os.environ | {"OMP_NUM_THREADS": threads}
                single = subprocess.run(
                    [str(binary), *args],
                    check=True,
                    capture_output=True,
                    text=True,
                    env=env,
                    timeout=30,
                ).stdout
                self.assertEqual(parse_records(single, "CP"), expected_cp)
                self.assertEqual(parse_records(single, "N"), expected_windows)
                self.assertEqual(parse_records(single, "ROW"), expected_rows)
                records = "\n".join(
                    line for line in single.splitlines() if not line.startswith("#")
                )
                if canonical_records is None:
                    canonical_records = records
                else:
                    self.assertEqual(records, canonical_records)

                for shard_count in (2, 4):
                    shard_paths = []
                    for shard_id in range(shard_count):
                        shard = root / f"thread-{threads}-count-{shard_count}-shard-{shard_id}.out"
                        result = subprocess.run(
                            [
                                str(binary), "--shard", str(shard_id),
                                str(shard_count), *args,
                            ],
                            check=True,
                            capture_output=True,
                            text=True,
                            env=env,
                            timeout=30,
                        )
                        shard.write_text(result.stdout, encoding="utf-8")
                        subprocess.run(
                            [
                                "python3", str(SCRIPT), "validate-shard",
                                *TINY_SCAN, str(shard),
                            ],
                            check=True,
                            capture_output=True,
                            text=True,
                        )
                        shard_paths.append(shard)

                    merged = root / f"thread-{threads}-count-{shard_count}-merged.out"
                    subprocess.run(
                        [
                            "python3", str(SCRIPT), "merge-shards", *TINY_SCAN,
                            "--output", str(merged), *(str(path) for path in shard_paths),
                        ],
                        check=True,
                        capture_output=True,
                        text=True,
                    )
                    merged_records = "\n".join(
                        line for line in merged.read_text(encoding="utf-8").splitlines()
                        if not line.startswith("#")
                    )
                    self.assertEqual(merged_records, records)
                    merged_output = merged.read_text(encoding="utf-8")
                    self.assertEqual(parse_records(merged_output, "CP"), expected_cp)
                    self.assertEqual(parse_records(merged_output, "N"), expected_windows)
                    self.assertEqual(parse_records(merged_output, "ROW"), expected_rows)

                    if threads == "1" and shard_count == 2:
                        malformed = root / "malformed.out"
                        lines = shard_paths[0].read_text(encoding="utf-8").splitlines()
                        for index, line in enumerate(lines):
                            fields = line.split()
                            if fields and fields[0] == "N":
                                fields[2] = "invalid"
                                lines[index] = " ".join(fields)
                                break
                        malformed.write_text("\n".join(lines) + "\n", encoding="utf-8")
                        invalid = subprocess.run(
                            [
                                "python3", str(SCRIPT), "validate-shard",
                                *TINY_SCAN, str(malformed),
                            ],
                            capture_output=True,
                            text=True,
                        )
                        self.assertNotEqual(invalid.returncode, 0)
                        self.assertIn("malformed window-count line", invalid.stderr)

                        missing_records = root / "missing-records.out"
                        lines = shard_paths[0].read_text(encoding="utf-8").splitlines()
                        missing_records.write_text(
                            "\n".join(
                                line for line in lines
                                if not line.startswith(("CP ", "N "))
                            ) + "\n",
                            encoding="utf-8",
                        )
                        missing = subprocess.run(
                            [
                                "python3", str(SCRIPT), "validate-shard",
                                *TINY_SCAN, str(missing_records),
                            ],
                            capture_output=True,
                            text=True,
                        )
                        self.assertNotEqual(missing.returncode, 0)
                        self.assertIn("expected checkpoints", missing.stderr)

                        inconsistent = root / "inconsistent.out"
                        lines = shard_paths[0].read_text(encoding="utf-8").splitlines()
                        checkpoint_records = []
                        window_records = []
                        for index, line in enumerate(lines):
                            fields = line.split()
                            if fields and fields[0] == "CP" and len(checkpoint_records) < 2:
                                checkpoint_records.append((index, fields))
                            elif fields and fields[0] == "N" and len(window_records) < 2:
                                window_records.append((index, fields))
                        first_prefix, second_prefix = (
                            checkpoint_records[0][1][2],
                            checkpoint_records[1][1][2],
                        )
                        checkpoint_records[0][1][2] = second_prefix
                        checkpoint_records[1][1][2] = first_prefix
                        first_window, second_window = (
                            window_records[0][1][1],
                            window_records[1][1][1],
                        )
                        window_records[0][1][1] = second_window
                        window_records[1][1][1] = first_window
                        for index, fields in checkpoint_records + window_records:
                            lines[index] = " ".join(fields)
                        inconsistent.write_text("\n".join(lines) + "\n", encoding="utf-8")
                        conflict = subprocess.run(
                            [
                                "python3", str(SCRIPT), "merge-shards", *TINY_SCAN,
                                "--output", str(root / "conflict.out"),
                                str(inconsistent), str(shard_paths[1]),
                            ],
                            capture_output=True,
                            text=True,
                        )
                        self.assertNotEqual(conflict.returncode, 0)
                        self.assertIn("disagree on checkpoint", conflict.stderr)

                        def with_columns(path: Path, name: str, columns: str) -> Path:
                            text = path.read_text(encoding="utf-8")
                            rewritten = root / name
                            rewritten.write_text(
                                "\n".join(
                                    line.rsplit(" ", 1)[0] + f" columns={columns}"
                                    if line.startswith("# shard=") else line
                                    for line in text.splitlines()
                                ) + "\n",
                                encoding="utf-8",
                            )
                            return rewritten

                        shard_one_text = shard_paths[1].read_text(encoding="utf-8")
                        start, end = map(
                            int,
                            shard_one_text.split(" columns=", 1)[1].split()[0].split(".."),
                        )
                        overlapping = with_columns(
                            shard_paths[1], "overlapping.out", f"{start - 1}..{end}",
                        )
                        overlap = subprocess.run(
                            [
                                "python3", str(SCRIPT), "merge-shards", *TINY_SCAN,
                                "--output", str(root / "overlap.out"),
                                str(shard_paths[0]), str(overlapping),
                            ],
                            capture_output=True,
                            text=True,
                        )
                        self.assertNotEqual(overlap.returncode, 0)
                        self.assertIn("column ranges must chain", overlap.stderr)

                        narrowed = with_columns(shard_paths[0], "narrowed.out", "0..1")
                        outside = subprocess.run(
                            [
                                "python3", str(SCRIPT), "validate-shard",
                                *TINY_SCAN, str(narrowed),
                            ],
                            capture_output=True,
                            text=True,
                        )
                        self.assertNotEqual(outside.returncode, 0)
                        self.assertIn("lies outside the shard's columns", outside.stderr)

                        faulty = root / "blocks-pi-fault"
                        subprocess.run(
                            [
                                "gcc", "-O2", "-fopenmp", "-DPI_FAULT_FROM=500000",
                                str(SOURCE), "-o", str(faulty), "-lm",
                            ],
                            check=True,
                            capture_output=True,
                            text=True,
                        )
                        fault = subprocess.run(
                            [str(faulty), "--shard", "1", "2", *args],
                            capture_output=True,
                            text=True,
                            env=env,
                            timeout=30,
                        )
                        self.assertNotEqual(fault.returncode, 0)
                        self.assertIn("count mismatch", fault.stderr)
                        self.assertNotIn("# shard=", fault.stdout)

                    missing = subprocess.run(
                        [
                            "python3", str(SCRIPT), "merge-shards", *TINY_SCAN,
                            "--output", str(root / "incomplete.out"), str(shard_paths[0]),
                        ],
                        capture_output=True,
                        text=True,
                    )
                    self.assertNotEqual(missing.returncode, 0)
                    self.assertIn("each shard id exactly once", missing.stderr)

if __name__ == "__main__":
    unittest.main()
