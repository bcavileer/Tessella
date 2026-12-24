"""Brute-force references for the workload's programs.

Written from the definitions and sharing no code with the C programs, so a match is evidence
of correctness, not only of consistency. Used by the unit tests and by `make check`.
"""

from __future__ import annotations

import math
from bisect import bisect_right


def odd_primes_below(x: int) -> list[int]:
    sieve = bytearray(b"\x01") * x
    sieve[:2] = b"\x00\x00"[: min(2, x)]
    for prime in range(2, math.isqrt(max(x - 1, 0)) + 1):
        if sieve[prime]:
            sieve[prime * prime :: prime] = b"\x00" * len(range(prime * prime, x, prime))
    return [prime for prime in range(3, x) if sieve[prime]]


def half_gaps(primes: list[int]) -> list[int]:
    return [(right - left) // 2 for left, right in zip(primes, primes[1:])]


def _difference_triangle(values: list[int], rows: int | None = None) -> list[list[int]]:
    count = len(values) if rows is None else min(rows, len(values))
    triangle = [values[:]]
    for _ in range(1, count):
        previous = triangle[-1]
        triangle.append([abs(left - right) for left, right in zip(previous, previous[1:])])
    return triangle


def _antidiagonal_slack(entries: list[int]) -> tuple[int, int]:
    total = 0
    maximum = 0
    for value in entries:
        if value >= 2:
            maximum = max(maximum, total + 2 * value)
        total += value
    return total, 1 + total - maximum


def antidiagonal_enumeration(
    x: int,
) -> list[tuple[int, int, int, int, tuple[int, ...], bool]]:
    """(e, ending prime, sigma, test slack, valid next gaps, complete) by exact enumeration."""
    primes = odd_primes_below(x)
    gaps = half_gaps(primes)
    triangle = _difference_triangle(gaps)
    records = []
    for e in range(len(gaps)):
        entries = [triangle[row][e - row] for row in range(e + 1)]
        total, slack = _antidiagonal_slack(entries)
        valid = []
        for next_gap in range(total + 5):
            value = next_gap
            for entry in entries:
                value = abs(value - entry)
            if value <= 1:
                valid.append(next_gap)
        expected = tuple(range(total + 2))
        valid_tuple = tuple(valid)
        records.append((e, primes[e + 1], total, slack, valid_tuple, valid_tuple == expected))
    return records


def antidiagonal_records(
    x: int, rows: int,
) -> list[tuple[int, int, tuple[int, ...], int, int, bool, int | None]]:
    """(e, ending prime, entries, sigma, slack, undecided, truncated sum) for each diagonal.

    The exact startup diagonals have no truncated sum because the current report excludes them
    from that statistic.
    """
    if rows < 1:
        raise ValueError("rows must be positive")
    primes = odd_primes_below(x)
    gaps = half_gaps(primes)
    if len(gaps) < rows:
        raise ValueError(f"X must include at least {rows} half-gaps")
    triangle = _difference_triangle(gaps, rows)
    records = []
    for e in range(len(gaps)):
        exact_start = e < rows - 1
        entry_count = e + 1 if exact_start else rows
        entries = tuple(triangle[row][e - row] for row in range(entry_count))
        total, slack = _antidiagonal_slack(list(entries))
        records.append((
            e, primes[e + 1], entries, total, slack, slack < 0,
            None if exact_start else total,
        ))
    return records


def _empty_antidiagonal_stats() -> dict[str, int]:
    return {
        "checked": 0,
        "undecided": 0,
        "first_undecided_prime": 0,
        "min_slack": (1 << 63) - 1,
        "min_slack_prime": 0,
        "row_k_max": 0,
        "last_big": -1,
        "max_sum": 0,
        "max_sum_prime": 0,
    }


def _record_antidiagonal(
    stats: dict[str, int], entries: list[int], prime: int, *, exact_start: bool,
) -> None:
    total, slack = _antidiagonal_slack(entries)
    stats["checked"] += 1
    if slack < 0:
        if stats["undecided"] == 0:
            stats["first_undecided_prime"] = prime
        stats["undecided"] += 1
    if slack < stats["min_slack"]:
        stats["min_slack"] = slack
        stats["min_slack_prime"] = prime
    if not exact_start:
        stats["row_k_max"] = max(stats["row_k_max"], entries[-1])
        stats["last_big"] = max(
            stats["last_big"],
            max((row for row, value in enumerate(entries) if value > 1), default=-1),
        )
        if total > stats["max_sum"]:
            stats["max_sum"] = total
            stats["max_sum_prime"] = prime


def _merge_antidiagonal_stats(target: dict[str, int], source: dict[str, int]) -> None:
    target["checked"] += source["checked"]
    if source["undecided"] and (
        not target["undecided"]
        or source["first_undecided_prime"] < target["first_undecided_prime"]
    ):
        target["first_undecided_prime"] = source["first_undecided_prime"]
    target["undecided"] += source["undecided"]
    if source["min_slack"] < target["min_slack"] or (
        source["min_slack"] == target["min_slack"]
        and source["min_slack_prime"] < target["min_slack_prime"]
    ):
        target["min_slack"] = source["min_slack"]
        target["min_slack_prime"] = source["min_slack_prime"]
    target["row_k_max"] = max(target["row_k_max"], source["row_k_max"])
    target["last_big"] = max(target["last_big"], source["last_big"])
    if source["max_sum"] > target["max_sum"]:
        target["max_sum"] = source["max_sum"]
        target["max_sum_prime"] = source["max_sum_prime"]


def antidiagonal_stats(
    x: int, rows: int, task_count: int,
) -> tuple[list[tuple[int, ...]], tuple[int, ...], str]:
    """Return unsharded CP records, TOTAL fields, and VERDICT for `antidiag X rows task_count`."""
    if task_count < 1:
        raise ValueError("task_count must be positive")
    step = (x + task_count - 1) // task_count
    interval = (task_count + 39) // 40
    checkpoints = [
        min(task * step, x)
        for task in range(1, task_count + 1)
        if task % interval == 0 or task == task_count
    ]
    return antidiagonal_report(x, rows, checkpoints)


def antidiagonal_report(
    x: int, rows: int, checkpoints: list[int],
) -> tuple[list[tuple[int, ...]], tuple[int, ...], str]:
    """Return CP, TOTAL and VERDICT for explicit half-open checkpoint ranges."""
    if x < 1 or not checkpoints or checkpoints[-1] != x or checkpoints != sorted(checkpoints):
        raise ValueError("expected ordered checkpoints ending at X")
    segments = [_empty_antidiagonal_stats() for _ in checkpoints]

    for _, prime, entries, _, _, _, truncated_sum in antidiagonal_records(x, rows):
        index = bisect_right(checkpoints, prime)
        _record_antidiagonal(
            segments[index], list(entries), prime, exact_start=truncated_sum is None,
        )

    cumulative = _empty_antidiagonal_stats()
    cp_records = []
    for hi, segment in zip(checkpoints, segments):
        _merge_antidiagonal_stats(cumulative, segment)
        cp_records.append((
            hi,
            cumulative["checked"],
            cumulative["undecided"],
            cumulative["row_k_max"],
            cumulative["last_big"],
            segment["min_slack"],
            segment["min_slack_prime"],
            segment["max_sum"],
            segment["max_sum_prime"],
        ))

    total = (
        cumulative["checked"],
        cumulative["undecided"],
        cumulative["first_undecided_prime"],
        cumulative["min_slack"],
        cumulative["min_slack_prime"],
        cumulative["row_k_max"],
        cumulative["last_big"],
    )
    if cumulative["row_k_max"] <= 1 and cumulative["undecided"] == 0:
        verdict = "VERDICT every antidiagonal complete"
    elif cumulative["row_k_max"] > 1:
        verdict = "VERDICT truncation not valid: raise K"
    else:
        verdict = "VERDICT some antidiagonals undecided"
    return cp_records, total, verdict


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


def mod_four_census(x: int, rows: int) -> tuple[list[int], list[tuple[int, ...]]]:
    """Row 0 is one bit per odd prime below `x`, set when that prime is 3 mod 4. Each later
    row is the exclusive or of neighbours. Returns row 0 and, for rows 1..`rows`, the tuple

        (half-gap row index, popcount of the row index, ones, width, lead, zrun, orun)

    where lead is the run of zeros starting at column 0, and zrun and orun are the longest
    runs of zeros and of ones, every run cut at the right edge of the triangle. Row r here
    agrees mod 2 with row r - 1 of the half-gap triangle."""
    bits = [1 if prime % 4 == 3 else 0 for prime in odd_primes_below(x)]
    out = []
    row = bits
    for depth in range(1, rows + 1):
        row = [left ^ right for left, right in zip(row, row[1:])]
        runs = {0: 0, 1: 0}
        best = {0: 0, 1: 0}
        lead = 0
        leading = True
        for bit in row:
            runs[bit] += 1
            runs[1 - bit] = 0
            best[bit] = max(best[bit], runs[bit])
            if bit:
                leading = False
            elif leading:
                lead += 1
        out.append(
            (depth - 1, bin(depth).count("1"), sum(row), len(row), lead, best[0], best[1])
        )
    return bits, out


def mod_four_correlation(x: int, separations: int) -> list[tuple[int, int, int]]:
    """For each separation r = 1..`separations`, the number of index pairs (j, j+r) below
    pi(x) whose primes disagree mod 4, with the number of pairs counted. Separation r is
    the two-point content of row r of the census triangle, which the triangle itself reaches
    only at the powers of two."""
    bits = [1 if prime % 4 == 3 else 0 for prime in odd_primes_below(x)]
    out = []
    for r in range(1, separations + 1):
        width = len(bits) - r
        out.append((r, sum(bits[j] ^ bits[j + r] for j in range(width)), width))
    return out


def self_determining_functionals(
    row0: list[int], rows: int, width: int, modulus: int, head: bool = False
) -> dict[tuple[int, ...], dict[int, int]]:
    """Every nonzero weight vector in `Z/modulus` of length `width` whose window functional

        F_j(x) = sum_i c_i * x_{j+i}   (mod modulus)

    is self-determining on the first `rows` steps of the difference triangle over `row0`:
    whenever two tested windows agree on F_j of a row they agree on F_j of the row below.
    With `head`, only the window at offset 0 of each row is tested. Returns a mapping from
    surviving weight vector to the forced map g, as the dict of the values g takes on the
    residues that actually occurred."""
    maps: dict[tuple[int, ...], dict[int, int] | None] = {}
    for index in range(modulus**width):
        weight, rest = [], index
        for _ in range(width):
            weight.append(rest % modulus)
            rest //= modulus
        if any(weight):
            maps[tuple(weight)] = {}
    row = list(row0)
    for _ in range(rows):
        if len(row) < width + 1:
            break
        nxt = [abs(left - right) for left, right in zip(row, row[1:])]
        offsets = [0] if head else range(len(row) - width)
        for weight, table in list(maps.items()):
            if table is None:
                continue
            for j in offsets:
                here = sum(c * row[j + i] for i, c in enumerate(weight)) % modulus
                below = sum(c * nxt[j + i] for i, c in enumerate(weight)) % modulus
                if table.setdefault(here, below) != below:
                    maps[weight] = None
                    break
        row = nxt
    return {weight: table for weight, table in maps.items() if table is not None}
