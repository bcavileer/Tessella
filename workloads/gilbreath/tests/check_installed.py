#!/usr/bin/env python3
"""Known-answer checks against the installed programs: `make check` runs this in the image.

Every expected value comes from a source independent of the C code: the brute-force
references in reference.py, or published exact values.

Usage: check_installed.py BIN_DIR
"""

from __future__ import annotations

import os
import struct
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

from reference import antidiagonal_report, brute_force_records, odd_primes_below, parse_records, sigma

# c_i = expected apex at depth i for iid Exp(1) inputs: OEIS A397880 / A395556, and
# M. M. Ross's exact values (note 09).
EXACT_C = {
    2: Fraction(7, 9),
    3: Fraction(227, 288),
    4: Fraction(778959731701, 1447295850000),
}
SIGMA_N = [1, 2, 3, 63, 64, 65, 127, 128, 129, 500, 1000]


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
    antidiag = str(bin_dir / "antidiag")
    validator = str(bin_dir / "antidiag-validate")
    gate = str(bin_dir / "antidiag-gate")
    out = run([antidiag, "--reference", "2000"])
    check("test-mismatch=0" in out, "antidiag test (*) agrees with enumeration, s=2000")

    def reject(argv: list[str], reason: str) -> None:
        result = subprocess.run(argv, capture_output=True, text=True, timeout=30)
        check(result.returncode == 1 and reason in result.stderr, f"antidiag rejects: {reason}")

    cases = (
        (6, 1, 6, 2, 1),        # First possible half-gap, empty shards and tasks.
        (17, 3, 2, 3, 2),       # First task ends before startup does.
        (18, 3, 2, 3, 4),       # X just above the prime excluded by the previous case.
        (41, 1, 3, 2, 1),       # Shards pass; the gate writes "raise K" and then fails.
        (41, 3, 2, 2, 4),       # The gate reports "undecided" without a shard or audit failure.
        (850_000, 3, 2, 2, 2),  # At least one task starts sieving above 3.
    )
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)
        for x, k, count, tasks, threads in cases:
            scan = ["--x", str(x), "--k", str(k)]
            expected_checked = len(odd_primes_below(x)) - 1
            shards = []
            checkpoints = []
            for index in range(count):
                lo, hi = index * x // count, (index + 1) * x // count
                step = (hi - lo + tasks - 1) // tasks
                checkpoints.extend(min(lo + task * step, hi) for task in range(1, tasks + 1))
                shard = directory / f"shard-{index}.out"
                shard.write_text(run([
                    antidiag, "--shard", str(index), str(count), str(x), str(k), str(tasks),
                ], threads), encoding="utf-8")
                run([validator, *scan, str(shard)])
                shards.append(str(shard))

            merged = directory / "merged.txt"
            gate_args = [gate, *scan, "--shards", str(count), "--output", str(merged)]
            cp, total, verdict = antidiagonal_report(x, k, checkpoints)
            gate_result = subprocess.run(
                [*gate_args, "--expected-checked", str(expected_checked), *reversed(shards)],
                capture_output=True, text=True, timeout=30,
            )
            raise_k = verdict.endswith("raise K")
            check(
                gate_result.returncode == (1 if raise_k else 0)
                and (not raise_k or "raise K" in gate_result.stderr),
                f"antidiag gate X={x}, K={k}: exit status for {verdict}",
            )
            records = merged.read_text(encoding="utf-8").splitlines()
            expected = [
                f"CP {' '.join(map(str, record[:5]))} | {' '.join(map(str, record[5:]))}"
                for record in cp
            ]
            expected.extend([
                "TOTAL checked {} undecided {} firstUndecidedP {} minSlack {} at {} "
                "rowKmax {} lastBig {}".format(*total),
                verdict,
            ])
            check(
                [line for line in records if not line.startswith("#")] == expected,
                f"antidiag X={x}, K={k}, {count} shards, {threads} thread(s): CP, TOTAL and VERDICT",
            )

            if (x, k) != (41, 3):
                continue
            original = Path(shards[0]).read_text(encoding="utf-8").splitlines(keepends=True)
            bad = directory / "bad-shard.out"
            options = [*gate_args, "--expected-checked", str(expected_checked)]
            reject([validator, "--x", "42", "--k", "3", shards[0]], "shard X or K")
            reject([validator, "--x", "41", "--k", "4", shards[0]], "shard X or K")
            reject([*options, shards[0]], "each shard index exactly once")
            reject([*options, shards[0], shards[0]], "each shard index exactly once")
            reject([*options, *shards, shards[0]], "each shard index exactly once")
            reject([*gate_args, "--expected-checked", str(expected_checked + 1), *shards],
                   "checked 10, expected 11")
            bad.write_text("".join(original[:-1]), encoding="utf-8")
            reject([validator, *scan, str(bad)], "missing SHARD_END")
            fields = original[2].split()
            fields[1] = str(int(fields[1]) + 1)
            bad.write_text(original[0] + original[1] + " ".join(fields) + "\n" + original[-1],
                           encoding="utf-8")
            reject([validator, *scan, str(bad)], "task ranges must be contiguous")
            fields = original[1].split()
            fields[7] = "11"  # Least-slack witness belongs to the next task.
            bad.write_text(original[0] + " ".join(fields) + "\n" + "".join(original[2:]),
                           encoding="utf-8")
            reject([validator, *scan, str(bad)], "invalid witness prime")
            fields = original[-1].split()
            fields[1] = str(int(fields[1]) + 1)
            bad.write_text("".join(original[:-1]) + " ".join(fields) + "\n", encoding="utf-8")
            reject([validator, *scan, str(bad)], "SHARD_END totals disagree")
            for old, new in (("hi=20", "hi=19"), ("hi=20", "hi=21"), ("lo=0", "lo=1")):
                bad.write_text(original[0].replace(old, new) + "".join(original[1:]),
                               encoding="utf-8")
                reject([*options, str(bad), shards[1]], "shard range disagrees")
            last = Path(shards[1]).read_text(encoding="utf-8")
            bad.write_text(last.replace("hi=41", "hi=40", 1), encoding="utf-8")
            reject([*options, shards[0], str(bad)], "shard range disagrees")

    reject([antidiag, "--shard", "0", "2", "14", "3", "2"],
           "shard 0 must contain the first K odd primes")


def check_sigma(bin_dir: Path) -> None:
    sigma_program = str(bin_dir / "sigma")
    validator = str(bin_dir / "sigma-validate")
    gate = str(bin_dir / "sigma-gate")
    out = run([sigma_program, *map(str, SIGMA_N)])
    got = {}
    for line in out.splitlines():
        fields = line.split()
        got[int(fields[1])] = int(fields[3])
    for n in SIGMA_N:
        check(got.get(n) == sigma(n), f"sigma_{n} = {sigma(n)}")

    picks = []
    n_list = ",".join(map(str, SIGMA_N))
    with tempfile.TemporaryDirectory() as temp:
        for threads in (1, 2, 4):
            for index, n in enumerate(SIGMA_N):
                result = run(
                    [sigma_program, "--pick", str(index), n_list],
                    threads=threads,
                )
                lines = result.splitlines()
                check(
                    len(lines) == 2
                    and lines[0] == f"# pick={index} n={n} list={n_list}"
                    and int(lines[1].split()[3]) == sigma(n),
                    f"sigma --pick {index}, {threads} thread(s)",
                )
                path = Path(temp) / f"pick-{threads}-{index}.out"
                path.write_text(result, encoding="utf-8")
                run([validator, "--n", n_list, str(path)])
                if threads == 1:
                    picks.append(str(path))
        output = Path(temp) / "sigma.txt"
        run([gate, "--n", n_list, "--known", "1000=507",
             "--output", str(output), *picks])
        check(
            output.read_text(encoding="utf-8").splitlines()
            == [f"n {n} sigma {sigma(n)}" for n in SIGMA_N],
            "sigma gate validates unique picks and known answer",
        )
    check_sigma_checkpoint(sigma_program)


def check_sigma_checkpoint(sigma_program: str) -> None:
    """Resuming from a saved bitset row gives the uninterrupted output; bad state is ignored."""
    n, other = "5000", "5001"

    def pick(value: str, checkpoint: Path | None, seconds: str = "60") -> tuple[str, str]:
        env = os.environ | {"OMP_NUM_THREADS": "2", "SHARD_CHECKPOINT_SECONDS": seconds}
        env.pop("SHARD_CHECKPOINT_FILE", None)
        if checkpoint is not None:
            env["SHARD_CHECKPOINT_FILE"] = str(checkpoint)
        result = subprocess.run(
            [sigma_program, "--pick", "0", value], check=True,
            capture_output=True, text=True, env=env, timeout=300,
        )
        return result.stdout, result.stderr

    with tempfile.TemporaryDirectory() as temp:
        saved = Path(temp) / "saved"
        expected, _ = pick(n, None)
        # Interval 0 saves every 1024 rows, so the file ends holding row 4096.
        out, _ = pick(n, saved, "0")
        check(out == expected and saved.stat().st_size > 0, "sigma saves checkpoints")

        resumed = Path(temp) / "resumed"
        resumed.write_bytes(saved.read_bytes())
        out, err = pick(n, resumed)
        check(out == expected and "sigma: resumed at row 4096" in err
              and " resumed_from=4096 " in err,
              "sigma resumes from a checkpoint with identical output")

        corrupt = bytearray(saved.read_bytes())
        corrupt[-9] ^= 1
        # The header is an 8-byte tag, then n, deep, row, total, ones, words as int64.
        extreme_row = bytearray(saved.read_bytes())
        extreme_row[24:32] = struct.pack("<q", -2**63)
        for name, content, value, reason in (
            ("empty", b"", n, None),
            ("corrupt", bytes(corrupt), n, "checksum mismatch"),
            ("short", saved.read_bytes()[:-1], n, "wrong size"),
            ("extreme-row", bytes(extreme_row), n, "inconsistent header"),
            ("other-n", saved.read_bytes(), other, "different n"),
        ):
            path = Path(temp) / name
            path.write_bytes(content)
            out, err = pick(value, path)
            fresh, _ = pick(value, None)
            check(
                out == fresh and "resumed" not in err
                and (reason is None or f"ignoring checkpoint ({reason})" in err),
                f"sigma starts fresh from {name} checkpoint",
            )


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
