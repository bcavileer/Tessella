"""Brute-force references for the workload's programs.

Written from the definitions and sharing no code with the C programs, so a match is evidence
of correctness, not only of consistency. Used by the unit tests and by `make check`.
"""

from __future__ import annotations

import math


def odd_primes_below(x: int) -> list[int]:
    sieve = bytearray(b"\x01") * x
    sieve[:2] = b"\x00\x00"[: min(2, x)]
    for prime in range(2, math.isqrt(max(x - 1, 0)) + 1):
        if sieve[prime]:
            sieve[prime * prime :: prime] = b"\x00" * len(range(prime * prime, x, prime))
    return [prime for prime in range(3, x) if sieve[prime]]


def half_gaps(primes: list[int]) -> list[int]:
    return [(right - left) // 2 for left, right in zip(primes, primes[1:])]


def brute_force_records(
    x: int, rows: int, checkpoints: list[int],
) -> tuple[list[tuple[int, ...]], list[tuple[int, ...]], list[tuple[int, ...]]]:
    """The CP, N and ROW records `blocks X rows W checkpoints...` should print."""
    primes = odd_primes_below(x)
    gaps = half_gaps(primes)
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


def sigma(n: int) -> int:
    """sigma_n: the sum of the last antidiagonal T(k, n-1-k), k = 0..n-1, of the triangle
    over the first n half-gaps of the odd primes."""
    x = 64
    while True:
        primes = odd_primes_below(x)
        if len(primes) >= n + 1:
            break
        x *= 2
    row = half_gaps(primes)[:n]
    total = 0
    for k in range(n):
        total += row[n - 1 - k]
        row = [abs(left - right) for left, right in zip(row, row[1:])]
    return total
