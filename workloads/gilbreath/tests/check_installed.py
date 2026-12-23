#!/usr/bin/env python3
"""Known-answer checks against the installed programs: `make check` runs this in the image.

Every expected value comes from a source independent of the C code: the brute-force
references in reference.py, or published exact values.

Usage: check_installed.py BIN_DIR
"""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

from reference import brute_force_records, parse_records, sigma

# c_i = expected apex at depth i for iid Exp(1) inputs: OEIS A397880 / A395556, and
# M. M. Ross's exact values (note 09).
EXACT_C = {
    2: Fraction(7, 9),
    3: Fraction(227, 288),
    4: Fraction(778959731701, 1447295850000),
}
SIGMA_N = [1, 2, 3, 63, 64, 65, 127, 128, 129, 500]


def run(argv: list[str], threads: int = 2, extra_env: dict[str, str] | None = None) -> str:
    env = os.environ | {"OMP_NUM_THREADS": str(threads)} | (extra_env or {})
    return subprocess.run(
        argv, check=True, capture_output=True, text=True, env=env, timeout=300,
    ).stdout


def check(condition: bool, message: str) -> None:
    if not condition:
        raise SystemExit(f"check failed: {message}")
    print(f"ok: {message}")


def check_blocks(bin_dir: Path) -> None:
    blocks = str(bin_dir / "blocks")
    deep_rows = str(bin_dir / "deep_rows.py")

    # The hand-checked cutoffs at X = 41 (one and several threads).
    x, rows, checkpoints = 41, 2, [3, 5, 7, 37, 41]
    expected = brute_force_records(x, rows, checkpoints)
    for threads in (1, 4):
        out = run([blocks, str(x), str(rows), "64", *map(str, checkpoints)], threads)
        got = tuple(parse_records(out, tag) for tag in ("CP", "N", "ROW"))
        check(got == expected, f"blocks X=41 records, {threads} thread(s)")

    # Shards, validator and merge at X = 10^6, R = 16.
    x, rows, checkpoints = 1_000_000, 16, [1_000, 10_000, 100_000, 1_000_000]
    expected = brute_force_records(x, rows, checkpoints)
    scan = [
        "--x", str(x), "--rows", str(rows),
        "--checkpoints", ",".join(map(str, checkpoints)),
        "--half-gaps", "78496",  # pi(10^6) - 2 = 78,498 - 2
    ]
    with tempfile.TemporaryDirectory() as temp:
        shards = []
        for shard in range(3):
            path = Path(temp) / f"shard-{shard}.out"
            path.write_text(run(
                [blocks, "--shard", str(shard), "3", str(x), str(rows), "16384",
                 *map(str, checkpoints)],
            ))
            run([deep_rows, "validate-shard", *scan, str(path)])
            shards.append(str(path))
        merged = Path(temp) / "merged.txt"
        run([deep_rows, "merge-shards", *scan, "--output", str(merged), *shards])
        text = merged.read_text()
        got = tuple(parse_records(text, tag) for tag in ("CP", "N", "ROW"))
        check(got == expected, "blocks 3 shards merged at X=10^6, R=16")


def check_antidiag(bin_dir: Path) -> None:
    out = run([str(bin_dir / "antidiag"), "--reference", "2000"])
    check("test-mismatch=0" in out, "antidiag test (*) agrees with enumeration, s=2000")


def check_sigma(bin_dir: Path) -> None:
    out = run([str(bin_dir / "sigma"), *map(str, SIGMA_N)])
    got = {}
    for line in out.splitlines():
        fields = line.split()
        got[int(fields[1])] = int(fields[3])
    for n in SIGMA_N:
        check(got.get(n) == sigma(n), f"sigma_{n} = {sigma(n)}")


def check_gilx(bin_dir: Path) -> None:
    for depth, value in EXACT_C.items():
        out = run([str(bin_dir / "gilx"), str(depth)], extra_env={"SYM": "1"})
        lines = out.splitlines()
        c_lines = [line.removeprefix("c = ") for line in lines if line.startswith("c = ")]
        check(len(c_lines) == 1 and Fraction(c_lines[0]) == value, f"gilx c_{depth} = {value}")
        check(any(line.endswith("vol = 1") for line in lines), f"gilx depth {depth} mass is 1")
        leaves = [int(line.split()[1]) for line in lines if line.startswith("weighted_leaves ")]
        check(leaves == [2 ** (depth * (depth + 1) // 2)], f"gilx depth {depth} cone count")


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    bin_dir = Path(sys.argv[1]).resolve()
    check_blocks(bin_dir)
    check_antidiag(bin_dir)
    check_sigma(bin_dir)
    check_gilx(bin_dir)
    print("all known-answer checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
