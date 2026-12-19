#!/usr/bin/env python3
"""Independent exact computation of c_i = E apex(depth i) for iid Exp(1) inputs.

Own implementation (not Ross's code): sign-pattern cones, rays from cddlib (GMP),
exact recursive "cone over facets" triangulation using integer ranks, so no
floating point anywhere. Checks that total exponential mass is exactly 1.
"""
import sys
from fractions import Fraction
from itertools import product
from math import gcd
from multiprocessing import Pool
import cdd.gmp as cdd


def rank(rows):
    M = [list(r) for r in rows]
    if not M:
        return 0
    m, n = len(M), len(M[0])
    r = 0
    for c in range(n):
        p = next((i for i in range(r, m) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        for i in range(r + 1, m):
            if M[i][c]:
                a, b = M[r][c], M[i][c]
                M[i] = [a * x - b * y for x, y in zip(M[i], M[r])]
        r += 1
        if r == m:
            break
    return r


def det(rows):
    M = [list(r) for r in rows]
    n = len(M)
    sign, prev = 1, 1
    for k in range(n - 1):
        p = next((i for i in range(k, n) if M[i][k] != 0), None)
        if p is None:
            return 0
        if p != k:
            M[k], M[p] = M[p], M[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]


def pattern(depth, signs):
    n = depth + 1
    row = [[int(i == k) for k in range(n)] for i in range(n)]
    cons, it = [], iter(signs)
    for _ in range(depth):
        nxt = []
        for j in range(len(row) - 1):
            s = next(it)
            f = [s * (x - y) for x, y in zip(row[j], row[j + 1])]
            cons.append(f)
            nxt.append(f)
        row = nxt
    return cons, row[0]


def rays_of(ineqs, n):
    mat = cdd.matrix_from_array([[0] + list(c) for c in ineqs],
                                rep_type=cdd.RepType.INEQUALITY)
    gen = cdd.copy_generators(cdd.polyhedron_from_matrix(mat))
    out = []
    for g in gen.array:
        v = [Fraction(x) for x in g[1:]]
        if g[0] == 0 and any(v):
            den = 1
            for x in v:
                den = den * x.denominator // gcd(den, x.denominator)
            iv = [int(x * den) for x in v]
            gg = 0
            for x in iv:
                gg = gcd(gg, abs(x))
            out.append(tuple(x // gg for x in iv))
    return out


def triangulate(S, ineqs, rays, d):
    """S: tuple of ray indices spanning a d-dim face. Returns list of d-tuples."""
    if len(S) == d:
        return [S]
    r0 = S[0]
    seen, out = set(), []
    for h in ineqs:
        tight = tuple(i for i in S if sum(a * b for a, b in zip(h, rays[i])) == 0)
        if r0 in tight or tight in seen or len(tight) < d - 1:
            continue
        if rank([rays[i] for i in tight]) != d - 1:
            continue
        seen.add(tight)
        for simp in triangulate(tight, ineqs, rays, d - 1):
            out.append((r0,) + simp)
    return out


def contrib(args):
    depth, signs = args
    n = depth + 1
    cons, apex = pattern(depth, signs)
    ineqs = cons + [[int(i == k) for k in range(n)] for i in range(n)]
    rays = rays_of(ineqs, n)
    if len(rays) < n or rank(rays) < n:
        return Fraction(0), Fraction(0), 0
    num = vol = Fraction(0)
    for simp in triangulate(tuple(range(len(rays))), ineqs, rays, n):
        V = [rays[i] for i in simp]
        D = abs(det(V))
        cs = [sum(v) for v in V]
        P = 1
        for c in cs:
            P *= c
        vol += Fraction(D, P)
        num += Fraction(D, P) * sum(Fraction(sum(a * b for a, b in zip(apex, v)), c)
                                    for v, c in zip(V, cs))
    return num, vol, 1


if __name__ == "__main__":
    depth = int(sys.argv[1])
    workers = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    nodes = depth * (depth + 1) // 2
    pats = [(depth, s) for s in product((1, -1), repeat=nodes)]
    num = vol = Fraction(0)
    feas = 0
    with Pool(workers) as pool:
        for a, b, f in pool.imap_unordered(contrib, pats, chunksize=64):
            num += a; vol += b; feas += f
    print(f"depth {depth}: patterns {len(pats)}, full-dim cones {feas}, mass {vol}")
    print(f"c_{depth} = {num} ~ {float(num):.12f}")
