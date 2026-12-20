#!/usr/bin/env python3
"""Validate deep-row scan output and compare it with runbook references."""

from __future__ import annotations

import argparse
import difflib
import re
import sys
from pathlib import Path


HEADER_RE = re.compile(
    r"^# X=(\d+) R=(\d+) half-gaps=(\d+) threads=(\d+)$",
    re.MULTILINE,
)
STAGES = {
    "pilot": {"x": 4_000_000_000, "rows": 2048, "half_gaps": 189_961_810},
    "full": {"x": 100_000_000_000, "rows": 4096, "half_gaps": 4_118_054_811},
    "tiny": {"x": 1_000_000, "rows": 16, "half_gaps": None},
}


def validate_output(stage: str, output: Path) -> None:
    if stage not in STAGES:
        raise ValueError(f"unknown stage: {stage}")
    text = output.read_text(encoding="utf-8")
    headers = HEADER_RE.findall(text)
    expected = STAGES[stage]
    if len(headers) != 1:
        raise ValueError("output must contain exactly one scanner header")
    x, rows, half_gaps, threads = map(int, headers[0])
    if x != expected["x"] or rows != expected["rows"]:
        raise ValueError(
            f"header mismatch: got X={x}, R={rows}; "
            f"expected X={expected['x']}, R={expected['rows']}"
        )
    expected_gaps = expected["half_gaps"]
    if expected_gaps is not None and half_gaps != expected_gaps:
        raise ValueError(f"header has {half_gaps} half-gaps, expected {expected_gaps}")
    if half_gaps < 1 or threads < 1:
        raise ValueError("header half-gap and thread counts must be positive")

    row_numbers = []
    for line in text.splitlines():
        if line.startswith("ROW "):
            fields = line.split()
            if len(fields) != 39 or not fields[1].isdigit():
                raise ValueError(f"malformed row line: {line[:100]}")
            row_numbers.append(int(fields[1]))
    if row_numbers != list(range(expected["rows"])):
        raise ValueError(
            f"expected rows 0..{expected['rows'] - 1} in order; "
            f"found {len(row_numbers)} rows"
        )


def normalized_lines(text: str, *, rows_below: int | None = None) -> list[str]:
    result: list[str] = []
    for line in text.splitlines():
        fields = line.split()
        if not fields:
            continue
        if fields[0] == "CP":
            if len(fields) < 9:
                raise ValueError(f"malformed checkpoint line: {line}")
            result.append(" ".join(fields[index] for index in (0, 1, 2, 3, 4, 5, 6, 8)))
        elif fields[0] == "N":
            result.append(" ".join(fields))
        elif fields[0] == "ROW":
            if len(fields) != 39 or not fields[1].isdigit():
                raise ValueError(f"malformed row line: {line[:100]}")
            row_number = int(fields[1])
            if rows_below is not None and row_number >= rows_below:
                continue
            selected = fields[:1] + [fields[1], fields[2], fields[4]]
            for class_index in range(11):
                offset = 6 + class_index * 3
                selected.extend((fields[offset], fields[offset + 1]))
            result.append(" ".join(selected))
    return result


def compare(stage: str, reference: Path, output: Path) -> None:
    validate_output(stage, output)
    reference_text = reference.read_text(encoding="utf-8")
    output_text = output.read_text(encoding="utf-8")
    if stage == "pilot":
        expected = normalized_lines(reference_text)
        actual = normalized_lines(output_text)
    elif stage == "full":
        expected = normalized_lines(reference_text)
        actual = normalized_lines(output_text, rows_below=512)
    else:
        raise ValueError("the tiny stage has no reference comparison")

    if actual != expected:
        diff = difflib.unified_diff(
            expected,
            actual,
            fromfile=str(reference),
            tofile=str(output),
            lineterm="",
        )
        raise ValueError("reference mismatch:\n" + "\n".join(diff))
    print("PILOT OK" if stage == "pilot" else "CHECKPOINTS OK; ROWS 0-511 OK")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="command", required=True)

    validate_parser = subparsers.add_parser("validate-output")
    validate_parser.add_argument("--stage", choices=STAGES, required=True)
    validate_parser.add_argument("output", type=Path)

    compare_parser = subparsers.add_parser("compare")
    compare_parser.add_argument("--stage", choices=("pilot", "full"), required=True)
    compare_parser.add_argument("--reference", type=Path, required=True)
    compare_parser.add_argument("output", type=Path)

    args = parser.parse_args()
    try:
        if args.command == "validate-output":
            validate_output(args.stage, args.output)
            print(f"{args.stage} output valid")
        else:
            compare(args.stage, args.reference, args.output)
    except (OSError, UnicodeDecodeError, ValueError) as exc:
        print(f"deep_rows: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
