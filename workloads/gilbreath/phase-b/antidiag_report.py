"""Validate antidiagonal shards and merge their statistics in prime order."""

from __future__ import annotations

import argparse
import re
import sys
from dataclasses import dataclass
from pathlib import Path


NO_SLACK = (1 << 63) - 1
HEADER = re.compile(
    r"# shard=([0-9]+) shards=([0-9]+) X=([0-9]+) K=([0-9]+) lo=([0-9]+) hi=([0-9]+)"
)


@dataclass(frozen=True)
class Stats:
    checked: int = 0
    undecided: int = 0
    first_undecided_prime: int = 0
    min_slack: int = NO_SLACK
    min_slack_prime: int = 0
    row_k_max: int = 0
    last_big: int = -1
    max_sum: int = 0
    max_sum_prime: int = 0

    @classmethod
    def parse(cls, fields: list[str], lo: int, hi: int, k: int) -> Stats:
        if len(fields) != 9:
            raise ValueError("expected nine statistics fields")
        stats = cls(*map(int, fields))
        if not 0 <= stats.undecided <= stats.checked:
            raise ValueError("invalid checked or undecided count")
        if not stats.checked and stats != cls():
            raise ValueError("invalid statistics for an empty range")
        if not 0 <= stats.row_k_max <= 65535 or not -1 <= stats.last_big < k:
            raise ValueError("invalid row extrema")
        if not 0 <= stats.max_sum <= k * 65535:
            raise ValueError("invalid maximum truncated sum")
        if stats.checked and not 1 - 65535 <= stats.min_slack <= 1 + k * 65535:
            raise ValueError("invalid minimum slack")
        if (stats.min_slack < 0) != bool(stats.undecided):
            raise ValueError("minimum slack disagrees with undecided count")
        for prime, present in (
            (stats.first_undecided_prime, stats.undecided),
            (stats.min_slack_prime, stats.checked),
            (stats.max_sum_prime, stats.max_sum),
        ):
            if present and not (lo <= prime < hi and prime >= 5 and prime % 2):
                raise ValueError(f"invalid witness prime {prime} for [{lo}, {hi})")
            if not present and prime:
                raise ValueError(f"unexpected witness prime {prime}")
        return stats

    def merge(self, other: Stats) -> Stats:
        slack, slack_prime = min(
            (self.min_slack, self.min_slack_prime),
            (other.min_slack, other.min_slack_prime),
        )
        total, total_prime = max(
            (self.max_sum, -self.max_sum_prime),
            (other.max_sum, -other.max_sum_prime),
        )
        return Stats(
            self.checked + other.checked,
            self.undecided + other.undecided,
            min(filter(None, (self.first_undecided_prime, other.first_undecided_prime)), default=0),
            slack, slack_prime,
            max(self.row_k_max, other.row_k_max),
            max(self.last_big, other.last_big),
            total, -total_prime,
        )


@dataclass(frozen=True)
class Shard:
    index: int
    count: int
    lo: int
    hi: int
    tasks: list[tuple[int, Stats]]


def read_shard(path: Path, x: int, k: int) -> Shard:
    try:
        text = path.read_text(encoding="utf-8")
        lines = text.splitlines()
        if not text.endswith("\n") or len(lines) < 3:
            raise ValueError("incomplete shard output")
        header = HEADER.fullmatch(lines[0])
        if header is None:
            raise ValueError("malformed shard header")
        index, count, actual_x, actual_k, lo, hi = map(int, header.groups())
        if (actual_x, actual_k) != (x, k):
            raise ValueError("shard X or K does not match the scan")
        if not 0 <= index < count:
            raise ValueError("invalid shard index or count")
        if (lo, hi) != (index * x // count, (index + 1) * x // count):
            raise ValueError("shard range disagrees with its partition")
        footer = lines[-1].split()
        if footer[:1] != ["SHARD_END"]:
            raise ValueError("missing SHARD_END")
        tasks = []
        cursor = lo
        aggregate = Stats()
        for line in lines[1:-1]:
            tag, start, end, *fields = line.split()
            if tag != "TASK":
                raise ValueError("expected TASK record")
            start, end = int(start), int(end)
            if start != cursor or not start <= end <= hi:
                raise ValueError("task ranges must be contiguous within the shard")
            first_endpoint = max(start, 5)
            if first_endpoint % 2 == 0:
                first_endpoint += 1
            endpoint_capacity = (
                0 if first_endpoint >= end else (end - 1 - first_endpoint) // 2 + 1
            )
            stats = Stats.parse(fields, start, end, k)
            if stats.checked > endpoint_capacity:
                raise ValueError(
                    f"checked count {stats.checked} exceeds {endpoint_capacity} odd endpoints "
                    f"in [{start}, {end})"
                )
            tasks.append((end, stats))
            aggregate = aggregate.merge(stats)
            cursor = end
        if cursor != hi:
            raise ValueError("task ranges do not reach the shard end")
        if Stats.parse(footer[1:], lo, hi, k) != aggregate:
            raise ValueError("SHARD_END totals disagree with task records")
        return Shard(index, count, lo, hi, tasks)
    except (OSError, ValueError) as error:
        raise ValueError(f"{path}: {error}") from error


def merge_shards(
    paths: list[Path], x: int, k: int, count: int, expected_checked: int, output: Path,
) -> None:
    shards = sorted((read_shard(path, x, k) for path in paths), key=lambda shard: shard.index)
    if len(shards) != count or any(
        (shard.index, shard.count) != (index, count) for index, shard in enumerate(shards)
    ):
        raise ValueError("expected each shard index exactly once with the requested shard count")
    cursor = 0
    for shard in shards:
        if shard.lo != cursor:
            raise ValueError("shard ranges must tile [0, X)")
        cursor = shard.hi
    if cursor != x:
        raise ValueError("shard ranges do not reach X")

    lines = ["# CP X_hi checked undecided rowKmax lastBig | segment: minSlack minSlackP maxSum maxSumP"]
    tasks = [task for shard in shards for task in shard.tasks]
    interval = (len(tasks) + 39) // 40
    cumulative = segment = Stats()
    for index, (hi, stats) in enumerate(tasks, 1):
        cumulative = cumulative.merge(stats)
        segment = segment.merge(stats)
        if index % interval == 0 or index == len(tasks):
            lines.append(
                f"CP {hi} {cumulative.checked} {cumulative.undecided} "
                f"{cumulative.row_k_max} {cumulative.last_big} | "
                f"{segment.min_slack} {segment.min_slack_prime} "
                f"{segment.max_sum} {segment.max_sum_prime}"
            )
            segment = Stats()

    if cumulative.checked != expected_checked:
        raise ValueError(f"checked {cumulative.checked}, expected {expected_checked}")
    lines.append(
        f"TOTAL checked {cumulative.checked} undecided {cumulative.undecided} "
        f"firstUndecidedP {cumulative.first_undecided_prime} minSlack {cumulative.min_slack} "
        f"at {cumulative.min_slack_prime} rowKmax {cumulative.row_k_max} lastBig {cumulative.last_big}"
    )
    if cumulative.row_k_max > 1:
        verdict = "truncation not valid: raise K"
    elif cumulative.undecided:
        verdict = "some antidiagonals undecided"
    else:
        verdict = "every antidiagonal complete"
    lines.append(f"VERDICT {verdict}")
    output.write_text("\n".join(lines) + "\n", encoding="utf-8")
    # The report is kept, but a truncation that is not valid certifies nothing.
    if cumulative.row_k_max > 1:
        raise ValueError(f"row K-1 has entry {cumulative.row_k_max} > 1: raise K")


def nonnegative(text: str) -> int:
    value = int(text)
    if value < 0:
        raise argparse.ArgumentTypeError("must be nonnegative")
    return value


def positive(text: str) -> int:
    value = nonnegative(text)
    if value == 0:
        raise argparse.ArgumentTypeError("must be positive")
    return value


def scan_parser(program: str) -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog=program, allow_abbrev=False)
    parser.add_argument("--x", required=True, type=positive)
    parser.add_argument("--k", required=True, type=positive)
    return parser


def validator_parser() -> argparse.ArgumentParser:
    parser = scan_parser("antidiag-validate")
    parser.add_argument("shard", type=Path)
    return parser


def gate_parser() -> argparse.ArgumentParser:
    parser = scan_parser("antidiag-gate")
    parser.add_argument("--shards", required=True, type=positive)
    parser.add_argument("--expected-checked", required=True, type=nonnegative)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("inputs", nargs="+", type=Path)
    return parser


def validate_main() -> int:
    args = validator_parser().parse_args()
    try:
        read_shard(args.shard, args.x, args.k)
    except ValueError as error:
        print(f"antidiag-validate: {error}", file=sys.stderr)
        return 1
    return 0


def gate_main() -> int:
    args = gate_parser().parse_args()
    try:
        merge_shards(args.inputs, args.x, args.k, args.shards, args.expected_checked, args.output)
    except (OSError, ValueError) as error:
        print(f"antidiag-gate: {error}", file=sys.stderr)
        return 1
    return 0
