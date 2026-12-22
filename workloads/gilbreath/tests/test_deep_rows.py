from __future__ import annotations

import math
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[3]
WORKLOAD = Path(__file__).resolve().parents[1]
SCRIPT = WORKLOAD / "phase-b/deep_rows.py"
SOURCE = WORKLOAD / "phase-b/blocks.c"

def brute_force_records(
    x: int, rows: int, checkpoints: list[int],
) -> tuple[list[tuple[int, ...]], list[tuple[int, ...]], list[tuple[int, ...]]]:
    sieve = bytearray(b"\x01") * x
    sieve[:2] = b"\x00\x00"
    for prime in range(2, math.isqrt(x) + 1):
        if sieve[prime]:
            sieve[prime * prime :: prime] = b"\x00" * len(range(prime * prime, x, prime))
    primes = [prime for prime in range(3, x) if sieve[prime]]
    gaps = [(right - left) // 2 for left, right in zip(primes, primes[1:])]
    triangle = [gaps]
    for _ in range(1, rows):
        previous = triangle[-1]
        triangle.append([abs(left - right) for left, right in zip(previous, previous[1:])])

    row_records = []
    for row, values in enumerate(triangle):
        row_max = max(values, default=0)
        row_max_col = values.index(row_max) if values else 0
        zero_runs = []
        index = 0
        while index < len(values):
            if values[index] != 0:
                index += 1
                continue
            start = index
            while index < len(values) and values[index] == 0:
                index += 1
            zero_runs.append((index - start, start))
        zero_max, zero_max_col = max(zero_runs, key=lambda run: (run[0], -run[1]), default=(0, 0))
        blocks = {cls: (0, 0, 0) for cls in range(1, 12)}
        nonzero = [index for index, value in enumerate(values) if value]
        group_start = 0
        while group_start < len(nonzero):
            value = values[nonzero[group_start]]
            group_end = group_start
            while (
                group_end + 1 < len(nonzero)
                and values[nonzero[group_end + 1]] == value
            ):
                group_end += 1
            if value >= 2:
                lo = nonzero[group_start - 1] + 1 if group_start else 0
                hi = (
                    nonzero[group_end + 1] - 1
                    if group_end + 1 < len(nonzero)
                    else len(values) - 1
                )
                cls = (value - 1).bit_length()
                length = hi - lo + 1
                old_length, old_value, old_col = blocks[cls]
                if length > old_length or (
                    length == old_length and length > 0 and (value, lo) < (old_value, old_col)
                ):
                    blocks[cls] = (length, value, lo)
            group_start = group_end + 1
        row_record = [row, row_max, row_max_col + 1, zero_max, zero_max_col + 1]
        for cls in range(1, 12):
            length, value, col = blocks[cls]
            row_record.extend((length, value, col + 1))
        row_records.append(tuple(row_record))

    checkpoint_records = []
    window_records = []
    for checkpoint in checkpoints:
        prefix = sum(prime < checkpoint for prime in primes) - 1
        best = (0, 0, 0, 0)
        deepest = 0
        counts = [0] * 40
        for row, values in enumerate(triangle):
            values = values[: max(0, prefix - row)]
            if any(value >= 2 for value in values):
                deepest = row + 1
            nonzero = [index for index, value in enumerate(values) if value]
            group_start = 0
            while group_start < len(nonzero):
                value = values[nonzero[group_start]]
                group_end = group_start
                while (
                    group_end + 1 < len(nonzero)
                    and values[nonzero[group_end + 1]] == value
                ):
                    group_end += 1
                if value >= 2:
                    first = nonzero[group_start]
                    last = nonzero[group_end]
                    lo = nonzero[group_start - 1] + 1 if group_start else 0
                    hi = (
                        nonzero[group_end + 1] - 1
                        if group_end + 1 < len(nonzero)
                        else len(values) - 1
                    )
                    zero_gaps = [first - lo]
                    zero_gaps.extend(
                        right - left - 1
                        for left, right in zip(
                            nonzero[group_start : group_end + 1],
                            nonzero[group_start + 1 : group_end + 1],
                        )
                    )
                    zero_gaps.append(hi - last)
                    length = hi - lo + 1
                    if length > best[0] or (
                        length == best[0] and length > 0 and (row, value, lo) < best[1:]
                    ):
                        best = (length, row, value, lo)
                    for k in range(1, min(40, length) + 1):
                        counts[k - 1] += length - k + 1 - sum(
                            max(0, gap - k + 1) for gap in zero_gaps
                        )
                group_start = group_end + 1
        checkpoint_records.append(
            (checkpoint, prefix, max(gaps[:max(0, prefix)], default=0), best[0],
             best[1], best[2], best[3] + 1, deepest)
        )
        window_records.append((prefix, *counts))
    return checkpoint_records, window_records, row_records


def parse_records(output: str, tag: str) -> list[tuple[int, ...]]:
    return [
        tuple(map(int, line.split()[1:]))
        for line in output.splitlines()
        if line.startswith(f"{tag} ")
    ]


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
                                "--stage", "tiny", str(shard),
                            ],
                            check=True,
                            capture_output=True,
                            text=True,
                        )
                        shard_paths.append(shard)

                    merged = root / f"thread-{threads}-count-{shard_count}-merged.out"
                    subprocess.run(
                        [
                            "python3", str(SCRIPT), "merge-shards", "--stage", "tiny",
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
                                "--stage", "tiny", str(malformed),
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
                                "--stage", "tiny", str(missing_records),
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
                                "python3", str(SCRIPT), "merge-shards", "--stage", "tiny",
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
                                "python3", str(SCRIPT), "merge-shards", "--stage", "tiny",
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
                                "--stage", "tiny", str(narrowed),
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
                            "python3", str(SCRIPT), "merge-shards", "--stage", "tiny",
                            "--output", str(root / "incomplete.out"), str(shard_paths[0]),
                        ],
                        capture_output=True,
                        text=True,
                    )
                    self.assertNotEqual(missing.returncode, 0)
                    self.assertIn("each shard id exactly once", missing.stderr)

    def test_tiny_scan_through_worker_and_fake_s3(self) -> None:
        if not shutil.which("gcc"):
            self.skipTest("gcc is required for the worker integration test")
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            s3_root = root / "s3"
            fake_bin = root / "bin"
            fake_bin.mkdir()
            subprocess.run(
                [
                    "gcc", "-O2", "-fopenmp", str(SOURCE),
                    "-o", str(fake_bin / "blocks"), "-lm",
                ],
                check=True,
                capture_output=True,
                text=True,
            )
            fake_aws = fake_bin / "aws"
            fake_aws.write_text(
                """#!/usr/bin/env python3
import os
from pathlib import Path
import shutil
import sys

args = sys.argv[1:]
root = Path(os.environ["FAKE_S3_ROOT"])

def path(uri):
    return root / uri.removeprefix("s3://")

if args[:2] == ["s3api", "list-objects-v2"]:
    key = args[args.index("--prefix") + 1]
    print(key if (root / args[args.index("--bucket") + 1] / key).exists() else "None")
elif args[:2] == ["s3", "cp"]:
    source, destination = args[2], args[3]
    src = path(source) if source.startswith("s3://") else Path(source)
    dst = path(destination) if destination.startswith("s3://") else Path(destination)
    if destination == "-":
        sys.stdout.write(src.read_text())
    else:
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)
else:
    raise SystemExit("unsupported fake aws command: " + repr(args))
""",
                encoding="utf-8",
            )
            fake_aws.chmod(0o755)
            worker = ROOT / "ops/worker.sh"
            command = f"bash {WORKLOAD / 'phase-b/deep-rows.sh'} run tiny {{shard_id}} 1"
            validator = (
                f"python3 {SCRIPT} validate-shard --stage tiny "
                '"$SHARD_OUT"'
            )
            env = os.environ | {
                "PATH": f"{fake_bin}:{os.environ['PATH']}",
                "FAKE_S3_ROOT": str(s3_root),
                "S3_BASE": "s3://bucket/prefix/run",
                "SHARD_ID": "0",
                "SHARD_CMD": command,
                "SHARD_VALIDATE_CMD": validator,
                "OMP_NUM_THREADS": "1",
                "BUILD_SHA": "test",
            }
            subprocess.run(
                ["bash", str(worker)],
                cwd=WORKLOAD,
                env=env,
                check=True,
                capture_output=True,
                text=True,
                timeout=60,
            )
            remote = s3_root / "bucket/prefix/run/shards/shard-00000"
            self.assertTrue(Path(f"{remote}.out").is_file())
            self.assertTrue(Path(f"{remote}.sha256").is_file())
            self.assertTrue(Path(f"{remote}.log").is_file())


if __name__ == "__main__":
    unittest.main()
