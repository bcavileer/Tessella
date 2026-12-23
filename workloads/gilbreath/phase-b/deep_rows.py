#!/usr/bin/env python3
"""Validate and merge deep-row scan outputs.

Every subcommand takes the scan's parameters (--x, --rows, --checkpoints and optionally
--half-gaps), which must match the arguments the scanner was run with. Run profiles pass the
same values to `blocks` and to this script.
"""

from __future__ import annotations

import argparse
import re
import sys
from dataclasses import dataclass
from pathlib import Path


HEADER_RE = re.compile(
    r"^# X=(\d+) R=(\d+) half-gaps=(\d+) threads=(\d+)$",
    re.MULTILINE,
)
SHARD_RE = re.compile(
    r"^# shard=(\d+) shards=(\d+) columns=(\d+)\.\.(\d+)$",
    re.MULTILINE,
)
@dataclass(frozen=True)
class Scan:
    """The parameters a scan was run with.

    half_gaps, when given, is pi(x) - 2 taken from a published table of prime counts, so the
    scanner's own count is checked against a source independent of it.
    """

    x: int
    rows: int
    checkpoints: tuple[int, ...]
    half_gaps: int | None = None


def validate_output(scan: Scan, output: Path) -> None:
    text = output.read_text(encoding="utf-8")
    headers = HEADER_RE.findall(text)
    if len(headers) != 1:
        raise ValueError("output must contain exactly one scanner header")
    x, rows, half_gaps, threads = map(int, headers[0])
    if x != scan.x or rows != scan.rows:
        raise ValueError(
            f"header mismatch: got X={x}, R={rows}; "
            f"expected X={scan.x}, R={scan.rows}"
        )
    expected_gaps = scan.half_gaps
    if expected_gaps is not None and half_gaps != expected_gaps:
        raise ValueError(f"header has {half_gaps} half-gaps, expected {expected_gaps}")
    if half_gaps < 1 or threads < 1:
        raise ValueError("header half-gap and thread counts must be positive")

    checkpoint_ids = []
    checkpoint_set = set()
    checkpoint_prefixes = []
    window_count_ids = []
    window_count_set = set()
    row_numbers = []
    for line in text.splitlines():
        fields = line.split()
        if not fields:
            continue
        if fields[0] == "CP":
            if len(fields) != 9 or not all(value.isdigit() for value in fields[1:]):
                raise ValueError(f"malformed checkpoint line: {line}")
            checkpoint_id = int(fields[1])
            if checkpoint_id in checkpoint_set:
                raise ValueError(f"duplicate checkpoint: {fields[1]}")
            checkpoint_set.add(checkpoint_id)
            checkpoint_ids.append(checkpoint_id)
            checkpoint_prefixes.append(int(fields[2]))
        elif fields[0] == "N":
            if len(fields) != 42 or not all(value.isdigit() for value in fields[1:]):
                raise ValueError(f"malformed window-count line: {line}")
            window_count_id = int(fields[1])
            if window_count_id in window_count_set:
                raise ValueError(f"duplicate window-count checkpoint: {fields[1]}")
            window_count_set.add(window_count_id)
            window_count_ids.append(window_count_id)
        elif fields[0] == "ROW":
            if len(fields) != 39 or not all(value.isdigit() for value in fields[1:]):
                raise ValueError(f"malformed row line: {line[:100]}")
            row_numbers.append(int(fields[1]))
    if checkpoint_ids != list(scan.checkpoints):
        raise ValueError(
            f"expected checkpoints {list(scan.checkpoints)}; found {checkpoint_ids}"
        )
    if window_count_ids != checkpoint_prefixes:
        raise ValueError(
            "window-count checkpoints do not match checkpoint records"
        )
    if row_numbers != list(range(scan.rows)):
        raise ValueError(
            f"expected rows 0..{scan.rows - 1} in order; "
            f"found {len(row_numbers)} rows"
        )


def witness_columns(text: str):
    """Yield (record, 1-based column) for every positive statistic's witness column."""
    for line in text.splitlines():
        fields = line.split()
        if not fields:
            continue
        if fields[0] == "CP" and int(fields[4]) > 0:
            yield f"checkpoint {fields[1]} stretch", int(fields[7])
        elif fields[0] == "ROW":
            row = fields[1]
            pairs = [(2, 3, "maximum"), (4, 5, "zero run")]
            pairs += [(index, index + 2, "stretch") for index in range(6, len(fields), 3)]
            for value, column, kind in pairs:
                if int(fields[value]) > 0:
                    yield f"row {row} {kind}", int(fields[column])


def validate_shard(scan: Scan, output: Path) -> tuple[int, int, int, int]:
    """Validate one shard and return (shard id, shard count, first column, end column).

    A shard owns the 0-based half-gap columns [first, end). Every witness column it reports
    must lie in that interval, so the declared interval is checked against the payload.
    """
    validate_output(scan, output)
    text = output.read_text(encoding="utf-8")
    shard_headers = SHARD_RE.findall(text)
    if len(shard_headers) != 1:
        raise ValueError("shard output must contain exactly one shard header")
    shard_id, shard_count, first, end = map(int, shard_headers[0])
    if shard_count < 1 or not 0 <= shard_id < shard_count:
        raise ValueError("shard header has an invalid shard id or count")
    half_gaps = int(HEADER_RE.findall(text)[0][2])
    if not 0 <= first < end <= half_gaps:
        raise ValueError(
            f"shard columns {first}..{end} are not a nonempty part of 0..{half_gaps}"
        )
    for record, column in witness_columns(text):
        if not first < column <= end:
            raise ValueError(
                f"{record} witness at column {column} lies outside the shard's "
                f"columns {first + 1}..{end}"
            )
    return shard_id, shard_count, first, end


def merge_shards(scan: Scan, shards: list[Path], output: Path) -> None:
    if not shards:
        raise ValueError("at least one shard output is required")
    parsed = []
    shard_count = None
    for path in shards:
        try:
            shard_id, count, start, end = validate_shard(scan, path)
        except ValueError as error:
            raise ValueError(f"{path}: {error}") from error
        text = path.read_text(encoding="utf-8")
        headers = HEADER_RE.findall(text)
        if shard_count is None:
            shard_count = count
        elif shard_count != count:
            raise ValueError("shard outputs disagree on shard count")

        cp_records = {}
        n_records = {}
        row_records = {}
        for line in text.splitlines():
            fields = line.split()
            if not fields:
                continue
            if fields[0] == "CP":
                if len(fields) != 9 or not all(value.isdigit() for value in fields[1:]):
                    raise ValueError(f"{path}: malformed checkpoint line: {line}")
                key = int(fields[1])
                if key in cp_records:
                    raise ValueError(f"{path}: duplicate checkpoint {key}")
                cp_records[key] = fields
            elif fields[0] == "N":
                if len(fields) != 42 or not all(value.isdigit() for value in fields[1:]):
                    raise ValueError(f"{path}: malformed window-count line: {line}")
                key = int(fields[1])
                if key in n_records:
                    raise ValueError(f"{path}: duplicate window-count checkpoint {key}")
                n_records[key] = fields
            elif fields[0] == "ROW":
                if len(fields) != 39 or not all(value.isdigit() for value in fields[1:]):
                    raise ValueError(f"{path}: malformed row line: {line}")
                key = int(fields[1])
                if key in row_records:
                    raise ValueError(f"{path}: duplicate row {key}")
                row_records[key] = fields
        parsed.append({
            "id": shard_id,
            "header": tuple(map(int, headers[0])),
            "columns": (start, end),
            "cp": cp_records,
            "n": n_records,
            "rows": row_records,
        })

    if shard_count is None:
        raise ValueError("no shard outputs were provided")
    by_id = {record["id"]: record for record in parsed}
    if len(by_id) != len(parsed) or set(by_id) != set(range(shard_count)):
        raise ValueError("shard outputs must contain each shard id exactly once")
    first = parsed[0]
    for record in parsed[1:]:
        if record["header"][:3] != first["header"][:3]:
            raise ValueError("shards disagree on X, row count or half-gap count")
        for key in ("cp", "n", "rows"):
            if record[key].keys() != first[key].keys():
                raise ValueError(f"shards disagree on {key} records")
    # The shards' owned columns must tile 0 .. half-gaps with no gap or overlap.
    column = 0
    for shard_id in range(shard_count):
        start, end = by_id[shard_id]["columns"]
        if start != column:
            raise ValueError(
                f"shard column ranges must chain: shard {shard_id} starts at {start}, "
                f"expected {column}"
            )
        column = end
    if column != first["header"][2]:
        raise ValueError(
            f"shard column ranges must chain: they end at {column}, "
            f"expected the half-gap count {first['header'][2]}"
        )

    merged_cp = {}
    merged_n = {}
    merged_rows = {}
    for shard_id in range(shard_count):
        record = by_id[shard_id]
        for key, fields in record["cp"].items():
            current = merged_cp.get(key)
            if current is None:
                merged_cp[key] = fields.copy()
            else:
                if fields[1:3] != current[1:3]:
                    raise ValueError(f"shards disagree on checkpoint {key} prefix")
                current[3] = str(max(int(current[3]), int(fields[3])))
                if int(fields[4]) > int(current[4]) or (
                    int(fields[4]) == int(current[4])
                    and int(fields[4]) > 0
                    and tuple(map(int, fields[5:8])) < tuple(map(int, current[5:8]))
                ):
                    current[4:8] = fields[4:8]
                current[8] = str(max(int(current[8]), int(fields[8])))
        for key, fields in record["n"].items():
            current = merged_n.get(key)
            if current is None:
                merged_n[key] = fields.copy()
            else:
                for index in range(2, len(fields)):
                    current[index] = str(int(current[index]) + int(fields[index]))
        for key, fields in record["rows"].items():
            current = merged_rows.get(key)
            if current is None:
                merged_rows[key] = fields.copy()
                continue
            if int(fields[2]) > int(current[2]) or (
                int(fields[2]) == int(current[2]) and int(fields[2]) > 0
                and int(fields[3]) < int(current[3])
            ):
                current[2:4] = fields[2:4]
            if int(fields[4]) > int(current[4]) or (
                int(fields[4]) == int(current[4]) and int(fields[4]) > 0
                and int(fields[5]) < int(current[5])
            ):
                current[4:6] = fields[4:6]
            for index in range(6, len(fields), 3):
                old_key = (int(current[index + 1]), int(current[index + 2]))
                new_key = (int(fields[index + 1]), int(fields[index + 2]))
                if int(fields[index]) > int(current[index]) or (
                    int(fields[index]) == int(current[index]) and int(fields[index]) > 0
                    and new_key < old_key
                ):
                    current[index:index + 3] = fields[index:index + 3]

    x, rows, half_gaps, _ = first["header"]
    threads = sum(record["header"][3] for record in parsed)
    lines = [
        f"# X={x} R={rows} half-gaps={half_gaps} threads={threads}",
        f"# merged-shards={shard_count}",
        "# checkpoints",
        "# X s H_s B_s B_row B_d B_col D_s",
        *(" ".join(merged_cp[key]) for key in sorted(merged_cp)),
    ]
    if int(merged_rows[rows - 1][2]) >= 2:
        lines.append(f"WARNING row {rows - 1} still has entries >= 2: raise R")
    lines.extend([
        "# windows N_s(k), k = 1..40, all classes (prefix sums of checkpoint deltas)",
        *(" ".join(merged_n[key]) for key in sorted(merged_n)),
        f"# rows (full range): row rowMax rowMaxCol zeroMax zeroMaxCol then per class c=1..11: blk d col",
        *(" ".join(merged_rows[key]) for key in sorted(merged_rows)),
    ])
    output.write_text("\n".join(lines) + "\n", encoding="utf-8")


def checkpoint_list(text: str) -> tuple[int, ...]:
    try:
        values = tuple(int(value) for value in text.split(","))
    except ValueError as error:
        raise argparse.ArgumentTypeError(f"checkpoints must be integers: {text}") from error
    if not values or list(values) != sorted(set(values)) or values[0] < 1:
        raise argparse.ArgumentTypeError("checkpoints must be positive and increasing")
    return values


def add_scan_arguments(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--x", type=int, required=True, help="primes below X")
    parser.add_argument("--rows", type=int, required=True, help="rows scanned (R)")
    parser.add_argument(
        "--checkpoints", type=checkpoint_list, required=True,
        help="comma-separated checkpoints, as passed to blocks",
    )
    parser.add_argument(
        "--half-gaps", type=int,
        help="expected half-gap count pi(X) - 2, from a published table",
    )


def scan_from(args: argparse.Namespace) -> Scan:
    return Scan(args.x, args.rows, args.checkpoints, args.half_gaps)


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="deep_rows.py", description=__doc__)
    subparsers = parser.add_subparsers(dest="command", required=True)

    validate_parser = subparsers.add_parser("validate-output")
    add_scan_arguments(validate_parser)
    validate_parser.add_argument("output", type=Path)

    shard_parser = subparsers.add_parser("validate-shard")
    add_scan_arguments(shard_parser)
    shard_parser.add_argument("output", type=Path)

    merge_parser = subparsers.add_parser("merge-shards")
    add_scan_arguments(merge_parser)
    merge_parser.add_argument("--output", type=Path, required=True)
    merge_parser.add_argument("shards", type=Path, nargs="+")
    return parser


def main() -> int:
    args = build_parser().parse_args()
    try:
        scan = scan_from(args)
        if args.command == "validate-output":
            validate_output(scan, args.output)
            print("output valid")
        elif args.command == "validate-shard":
            validate_shard(scan, args.output)
            print("shard output valid")
        elif args.command == "merge-shards":
            merge_shards(scan, args.shards, args.output)
            validate_output(scan, args.output)
            print(f"merged {len(args.shards)} shards to {args.output}; output valid")
    except (OSError, UnicodeDecodeError, ValueError) as exc:
        print(f"deep_rows: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
