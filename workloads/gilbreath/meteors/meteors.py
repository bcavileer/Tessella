#!/usr/bin/env python3
"""Meteors in the Gilbreath triangle of the first N primes.

Row 0 is the primes 2, 3, 5, ...; row k is |row(k-1)[i+1] - row(k-1)[i]|, so
entry d_k[i] depends on primes p_i..p_{i+k}. For k >= 1 the first entry is the
wall of 1s; every other entry is even, and "settled" means 0 or 2.

A meteor cell is an entry > 2 off the wall (column i >= 1). Two meteor cells
belong to the same meteor when one is a direct parent of the other
((k,i) feeds (k+1,i-1) and (k+1,i)). A meteor is a connected set of such cells.
For each meteor we report the row it starts in, the deepest row it reaches,
how many cells it has, the gaps in row 1 that launched it, and the biggest one.
Once a row is fully settled every later row is too, so we stop there.

Usage: python3 meteors.py [N]   (default 1,000,000; needs numpy and scipy)
"""
import sys
import numpy as np
from scipy import ndimage

N = int(sys.argv[1]) if len(sys.argv) > 1 else 1_000_000


def first_primes(n):
    limit = 100 if n < 26 else int(n * (np.log(n) + np.log(np.log(n)))) + 10
    sieve = np.ones(limit + 1, dtype=bool)
    sieve[:2] = False
    for q in range(2, int(limit ** 0.5) + 1):
        if sieve[q]:
            sieve[q * q::q] = False
    p = np.flatnonzero(sieve)[:n]
    assert len(p) == n
    return p.astype(np.int64)


p = first_primes(N)
gap1 = np.abs(np.diff(p))  # row 1; gap1[i] = p_{i+1} - p_i

# Build the triangle row by row, keeping only the meteor mask and row maxima.
mask_rows, row_max = [], []
row = p.copy()
while True:
    row = np.abs(np.diff(row))
    assert row[0] == 1, f"Gilbreath fails at row {len(mask_rows) + 1}"
    m = np.zeros(N, dtype=bool)
    m[1:len(row)] = row[1:] > 2
    if not m.any():
        break
    mask_rows.append(m)
    row_max.append(int(row[1:].max()))
M = np.array(mask_rows)  # M[k-1, i] is row k
K = len(mask_rows)
settled_row = K + 1

# Parent/child adjacency: (k,i)-(k+1,i) and (k,i)-(k+1,i-1). Symmetric stencil.
st = np.zeros((3, 3), dtype=bool)
st[1, 1] = st[0, 1] = st[0, 2] = st[2, 1] = st[2, 0] = True
lab, n = ndimage.label(M, structure=st)
ks, cs = np.nonzero(lab)
L = lab[ks, cs]
rows_ = ks + 1
size = np.bincount(L, minlength=n + 1)
kmin = np.full(n + 1, 10 ** 9)
np.minimum.at(kmin, L, rows_)
kmax = np.zeros(n + 1, dtype=np.int64)
np.maximum.at(kmax, L, rows_)
cmin = np.full(n + 1, 10 ** 9)
np.minimum.at(cmin, L, cs)
cmax = np.zeros(n + 1, dtype=np.int64)
np.maximum.at(cmax, L, cs)
# Launching gaps: row-1 cells of each meteor.
top = rows_ == 1
launch_count = np.bincount(L[top], minlength=n + 1)
gmax = np.zeros(n + 1, dtype=np.int64)
np.maximum.at(gmax, L[top], gap1[cs[top]])
gmax_col = np.zeros(n + 1, dtype=np.int64)
order = np.lexsort((cs[top], gap1[cs[top]]))  # ascending gap, last write = biggest gap
gmax_col[L[top][order]] = cs[top][order]
# Peak value inside the meteor
vals = np.zeros(len(L), dtype=np.int64)
row = p.copy()
for k in range(1, K + 1):
    row = np.abs(np.diff(row))
    sel = rows_ == k
    vals[sel] = row[cs[sel]]
vmax = np.zeros(n + 1, dtype=np.int64)
np.maximum.at(vmax, L, vals)

ids = np.arange(1, n + 1)
depth = kmax[ids]
print(f"N = {N:,} primes, largest prime {p[-1]:,}, largest gap {gap1.max()}")
print(f"Last row with any meteor cell: {K}. Row {settled_row} onward is a 1 then only 0s and 2s.")
print(f"Meteor cells: {len(L):,}. Meteors (connected pieces): {n:,}.")
print(f"Meteors launched from row 1: {(kmin[ids] == 1).sum():,}; starting lower: {(kmin[ids] > 1).sum():,}")
print(f"Meteors that touch the wall (reach column 1): {(cmin[ids] == 1).sum():,}")
print()
print("Row profile: row, meteor cells, first meteor column, max entry off the wall")
for k in range(1, K + 1):
    if k <= 10 or k % 10 == 0 or k > K - 4:
        cols = np.flatnonzero(M[k - 1])
        print(f"  {k:4d} {len(cols):9,d} {cols[0]:9d} {row_max[k-1]:4d}")
print()
print("Deepest row reached, over all meteors:")
edges = [1, 2, 3, 5, 10, 20, 30, 50, 75, 100, 125, 150]
for a, b in zip(edges[:-1], edges[1:]):
    c = ((depth >= a) & (depth < b)).sum()
    print(f"  rows {a:3d}-{b-1:3d}: {c:7,d}  ({100*c/n:5.2f}%)")
for q in (0.5, 0.9, 0.99, 0.999):
    print(f"  quantile {q}: depth {int(np.quantile(depth, q))}")
print(f"  mean depth {depth.mean():.2f}")
print()
print("Depth by the biggest gap in the meteor:")
g = gmax[ids]
for a, b in [(4, 10), (10, 20), (20, 40), (40, 60), (60, 80), (80, 100), (100, 120), (120, 156)]:
    s = (g >= a) & (g < b)
    if s.any():
        print(f"  biggest gap {a:3d}-{b-1:3d}: {s.sum():6,d} meteors, mean depth {depth[s].mean():6.2f}, "
              f"median {int(np.median(depth[s])):3d}, max {depth[s].max():3d}")
has = g > 0
print(f"  corr(biggest gap, depth) = {np.corrcoef(g[has], depth[has])[0,1]:.3f}")
print()
print("Top 20 meteors by depth:")
top_ids = ids[np.lexsort((-size[ids], -depth))][:20]
for c in top_ids:
    j = gmax_col[c]
    print(f"  depth {kmax[c]:3d}  cells {size[c]:5,d}  launched by {launch_count[c]:3d} gaps, biggest {gmax[c]:3d} "
          f"after p={p[j]:,} (#{j+1:,}); peak value {vmax[c]:3d}; columns {cmin[c]:,}-{cmax[c]:,}")
print()
print("The 15 biggest gaps and the depth of their meteor:")
for j in np.argsort(-gap1, kind="stable")[:15]:
    c = lab[0, j]
    print(f"  gap {gap1[j]:3d} after {p[j]:,}: meteor depth {kmax[c]:3d}, cells {size[c]:5,d}, "
          f"launched by {launch_count[c]} gaps")
