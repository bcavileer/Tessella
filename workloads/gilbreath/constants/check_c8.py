#!/usr/bin/env python3
"""Check a finished c8 run from the shard runner's summary.json and print c8.

This reads the audit summary of the shard runner that ran c8 on 21 December 2026, whose
built-in exact gates main's runner no longer has.

Checks: every shard ok, both exact gates (total volume exactly 1, weighted count
exactly 2^36), the fraction is in lowest terms, and c8 agrees with the Monte Carlo
estimate from mc.c (D = 8, W = 65536, 2,000,000 batches, seed 8802:
0.3167934853 +- 0.0000021, which matches the exact c2, c3, c4 and c7 within 1.5 sigma).

Usage: python3 check_c8.py path/to/summary.json
"""

from __future__ import annotations

import json
import math
import sys
from decimal import Decimal, getcontext
from fractions import Fraction

sys.set_int_max_str_digits(0)  # c₈'s numerator and denominator have about 5,000 digits

N_SHARDS = 2000
EXPECTED_COUNT = 2 ** 36
MC_MEAN = 0.3167934853
MC_STDERR = 2.08e-6
# c7 from note 16, for the ordering check c8 < c7.
C7_APPROX = 0.491265850785812


def main(path: str) -> int:
    with open(path, encoding="utf-8") as handle:
        summary = json.load(handle)
    failures = []

    status = summary.get("status_counts", {})
    if status != {"ok": N_SHARDS}:
        failures.append(f"status counts {status}, expected {{'ok': {N_SHARDS}}}")
    if summary.get("n_shards") != N_SHARDS:
        failures.append(f"n_shards {summary.get('n_shards')}, expected {N_SHARDS}")

    gates = summary.get("merge_gates") or {}
    if not gates.get("exact_gates_passed"):
        failures.append("exact gates did not pass")
    if gates.get("volume_sum") != "1":
        failures.append(f"volume_sum {gates.get('volume_sum')!r}, expected '1'")
    if gates.get("count_sum") != EXPECTED_COUNT or gates.get("expected_count") != EXPECTED_COUNT:
        failures.append(
            f"count_sum {gates.get('count_sum')} / expected_count {gates.get('expected_count')}, "
            f"expected {EXPECTED_COUNT}"
        )

    text = gates.get("c_sum")
    if not isinstance(text, str) or "/" not in text:
        failures.append(f"c_sum missing or not a fraction: {text!r}")
        for line in failures:
            print("FAIL", line)
        return 1
    num_text, den_text = text.split("/")
    num, den = int(num_text), int(den_text)
    if math.gcd(num, den) != 1:
        failures.append("c_sum is not in lowest terms")
    c8 = Fraction(num, den)

    getcontext().prec = 40
    decimal = Decimal(num) / Decimal(den)
    z = (float(c8) - MC_MEAN) / MC_STDERR
    if abs(z) > 4:
        failures.append(f"c8 is {z:.1f} standard errors from the Monte Carlo estimate")
    if not 0 < float(c8) < C7_APPROX:
        failures.append("c8 is not between 0 and c7")

    metrics = gates.get("metrics", {})
    print(f"c8 = {num}/{den}")
    print(f"   numerator {len(num_text)} digits, denominator {len(den_text)} digits")
    print(f"   = {decimal}")
    print(f"   8 * c8 = {Decimal(8) * decimal:.12f}")
    print(f"Monte Carlo {MC_MEAN} +- {MC_STDERR}: difference {z:+.2f} standard errors")
    print(f"DET_FALLBACKS {metrics.get('DET_FALLBACKS')}, maxRays {metrics.get('maxRays')}")
    wall = summary.get("wall_seconds", {})
    print(f"shard wall seconds: p50 {wall.get('p50')}, p95 {wall.get('p95')}, max {wall.get('max')}")
    for line in failures:
        print("FAIL", line)
    print("all checks passed" if not failures else f"{len(failures)} check(s) failed")
    return 0 if not failures else 1


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        sys.exit(2)
    sys.exit(main(sys.argv[1]))
