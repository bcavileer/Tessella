"""Validate picked sigma results and gate a complete list of picks."""

from __future__ import annotations

import argparse
import re
import sys
from decimal import Decimal
from pathlib import Path

HEADER = re.compile(r"# pick=([0-9]+) n=([0-9]+) list=([0-9]+(?:,[0-9]+)*)")
RESULT = re.compile(
    r"n ([0-9]+) sigma ([0-9]+) sigma/n ([0-9]+\.[0-9]{5}) "
    r"bitRowsFrom (-?[0-9]+) onesInBitPart ([0-9]+)"
)


def parse_n_list(text: str) -> list[int]:
    try:
        values = [int(value) for value in text.split(",")]
    except ValueError as error:
        raise argparse.ArgumentTypeError("n list must be comma-separated positive integers") from error
    if not values or any(value <= 0 for value in values) or len(set(values)) != len(values):
        raise argparse.ArgumentTypeError("n list must contain unique positive integers")
    return values


def read_pick(path: Path, expected_list: list[int]) -> tuple[int, int, int]:
    try:
        lines = path.read_text(encoding="utf-8").splitlines()
    except OSError as error:
        raise ValueError(f"{path}: {error}") from error
    if len(lines) != 2:
        raise ValueError(f"{path}: expected exactly a header and one result line")
    header = HEADER.fullmatch(lines[0])
    result = RESULT.fullmatch(lines[1])
    if not header or not result:
        raise ValueError(f"{path}: malformed pick header or result line")
    index, header_n = int(header[1]), int(header[2])
    try:
        header_list = parse_n_list(header[3])
    except argparse.ArgumentTypeError as error:
        raise ValueError(f"{path}: malformed header n list") from error
    result_n, sigma = int(result[1]), int(result[2])
    ratio = Decimal(result[3])
    bit_rows_from, ones_in_bit_part = int(result[4]), int(result[5])
    if header_list != expected_list:
        raise ValueError(f"{path}: header n list does not match the requested list")
    if index >= len(expected_list) or header_n != expected_list[index]:
        raise ValueError(f"{path}: pick index and header n do not match")
    if result_n != header_n:
        raise ValueError(f"{path}: result n does not match the header")
    if not 0 <= sigma <= result_n * 65535:
        raise ValueError(f"{path}: sigma is outside the representable half-gap bound")
    if abs(ratio - Decimal(sigma) / result_n) > Decimal("0.000005"):
        raise ValueError(f"{path}: sigma/n does not agree with sigma and n")
    if not -1 <= bit_rows_from <= result_n - 2:
        raise ValueError(f"{path}: bitRowsFrom is outside the possible row range")
    if ones_in_bit_part > sigma:
        raise ValueError(f"{path}: onesInBitPart exceeds sigma")
    if ones_in_bit_part > result_n - bit_rows_from - 1:
        raise ValueError(f"{path}: onesInBitPart exceeds the number of bitset rows")
    if bit_rows_from == -1 and ones_in_bit_part:
        raise ValueError(f"{path}: onesInBitPart must be zero when the bitset phase is absent")
    return index, result_n, sigma


def parse_known(text: str) -> tuple[int, int]:
    try:
        n_text, value_text = text.split("=", 1)
        n, value = int(n_text), int(value_text)
    except ValueError as error:
        raise argparse.ArgumentTypeError("known answer must have the form N=SIGMA") from error
    if n < 1 or value < 0:
        raise argparse.ArgumentTypeError("known n must be positive and sigma nonnegative")
    return n, value


def validator_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="sigma-validate", allow_abbrev=False)
    parser.add_argument("--n", required=True, type=parse_n_list)
    parser.add_argument("shard", type=Path)
    return parser


def gate_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="sigma-gate", allow_abbrev=False)
    parser.add_argument("--n", required=True, type=parse_n_list)
    parser.add_argument("--known", required=True, action="append", type=parse_known)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("inputs", nargs="+", type=Path)
    return parser


def validate_main() -> int:
    args = validator_parser().parse_args()
    try:
        read_pick(args.shard, args.n)
    except ValueError as error:
        print(f"sigma-validate: {error}", file=sys.stderr)
        return 1
    return 0


def gate_main() -> int:
    args = gate_parser().parse_args()
    try:
        if len(args.inputs) != len(args.n):
            raise ValueError("number of outputs does not match the n list")
        picks = [read_pick(path, args.n) for path in args.inputs]
        by_index = {}
        for index, n, value in picks:
            if index in by_index:
                raise ValueError(f"duplicate output for pick index {index}")
            by_index[index] = (n, value)
        if set(by_index) != set(range(len(args.n))):
            raise ValueError("every pick index must appear exactly once")
        for n, expected in args.known:
            if n not in args.n:
                raise ValueError(f"known n={n} is not in the n list")
            if by_index[args.n.index(n)][1] != expected:
                raise ValueError(f"sigma_{n} does not match known value {expected}")
        lines = [f"n {n} sigma {by_index[index][1]}" for index, n in enumerate(args.n)]
        args.output.write_text("\n".join(lines) + "\n", encoding="utf-8")
    except (OSError, ValueError) as error:
        print(f"sigma-gate: {error}", file=sys.stderr)
        return 1
    return 0
