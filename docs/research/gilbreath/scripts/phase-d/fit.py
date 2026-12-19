"""Summarize dense.c output: how failure episodes per seed scale across dyadic bins.

python3 fit.py out1.txt out2.txt ...

For each bin [2^k, 2^(k+1)) with k >= 8, E_k is the mean number of failure episodes
(maximal runs of n with b_n >= 2) per seed. If failures in a bin behave like
independent rare events at rate ~ n^(-theta), then E_k ~ 2^(k(1-theta)). The fit is
a Poisson-weighted least squares of log(E_k) on k (bins with no episodes enter with
a +0.5 continuity correction). It prints theta = 1 - slope/log 2, the total number
of episodes after n = 256, and the seeds still failing in the last two full bins.
theta > 1 (episodes shrinking) points to finitely many failures; theta < 1 to failures
recurring forever. Treat the error bar as a rough guide: episodes in one seed are not
independent.
"""
import math, sys

for path in sys.argv[1:]:
    head, rows = None, []
    for line in open(path):
        if line.startswith('# model'): head = line[2:].strip()
        if line.startswith('BIN'):
            f = line.split()
            lo, hi = int(f[1]), int(f[2])
            if lo >= 256 and hi == 2 * lo - 1 and len(f) >= 10:
                rows.append((lo, float(f[8]), int(f[9])))
    if not rows:
        print(f"{path}: no episode columns (old format)"); continue
    seeds = int(head.split('seeds=')[1])
    xs, ys, ws = [], [], []
    for lo, e, sf in rows:
        k = e * seeds
        xs.append(math.log2(lo)); ys.append(math.log((k + 0.5) / seeds)); ws.append(k + 0.5)
    W = sum(ws); mx = sum(w * x for w, x in zip(ws, xs)) / W; my = sum(w * y for w, y in zip(ws, ys)) / W
    sxx = sum(w * (x - mx) ** 2 for w, x in zip(ws, xs)); sxy = sum(w * (x - mx) * (y - my) for w, x, y in zip(ws, xs, ys))
    slope = sxy / sxx / math.log(2); se = math.sqrt(1 / sxx) / math.log(2)
    total = sum(e * seeds for _, e, _ in rows)
    tail = ' '.join(f"{lo}:{sf}" for lo, _, sf in rows[-2:])
    print(f"{head:42s} theta {1 - slope:5.2f} +- {se:4.2f}  episodes(n>=256) {total:7.0f}  seeds failing {tail}")
