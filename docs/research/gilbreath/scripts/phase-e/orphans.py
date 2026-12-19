"""Garden-of-Eden words of the Gilbreath map on {0, ..., D}^N.

A word w_0 .. w_{L-1} over {0..D} is in the image (has a preimage) iff some
x_0 .. x_L in {0..D} has |x_i - x_{i+1}| = w_i. The set of possible x_i given
w_0..w_{i-1} evolves deterministically, so image words are the paths of a finite
automaton on subsets of {0..D}. This counts image words of each length (by a
transfer count over reachable subsets), the orphans (D+1)^L - image, and the
minimal orphans (orphans whose proper factors are all image words), and estimates
the entropy of the image subshift from the growth of the image count.

python3 orphans.py Dmax Lmax
"""
import math, sys
from collections import Counter

def step(S, w, D):
    T = set()
    for x in S:
        for y in (x - w, x + w):
            if 0 <= y <= D: T.add(y)
    return frozenset(T)

def counts(D, L):
    full = frozenset(range(D + 1))
    cur = Counter({full: 1})
    out = []
    for _ in range(L):
        nxt = Counter()
        for S, c in cur.items():
            for w in range(D + 1):
                T = step(S, w, D)
                if T: nxt[T] += c
        cur = nxt
        out.append(sum(cur.values()))
    return out

def image_words(D, L):
    full = frozenset(range(D + 1)); words = {(): full}
    for _ in range(L):
        nw = {}
        for wd, S in words.items():
            for w in range(D + 1):
                T = step(S, w, D)
                if T: nw[wd + (w,)] = T
        words = nw
    return set(words)

def minimal_orphans(D, L):
    img = [set([()])] + [image_words(D, l) for l in range(1, L + 1)]
    res = []
    for l in range(1, L + 1):
        import itertools
        for wd in itertools.product(range(D + 1), repeat=l):
            if wd in img[l]: continue
            if wd[1:] in img[l - 1] and wd[:-1] in img[l - 1]: res.append(wd)
    return res

Dmax, Lmax = int(sys.argv[1]), int(sys.argv[2])
for D in range(1, Dmax + 1):
    c = counts(D, Lmax)
    ent = math.log(c[-1] / c[-2]) if len(c) > 1 else float('nan')
    print(f"D={D}: image words by length {c}")
    print(f"      orphans {[(D + 1) ** (l + 1) - c[l] for l in range(Lmax)]}")
    print(f"      entropy estimate log(N_L/N_(L-1)) = {ent:.6f}  vs full shift log(D+1) = {math.log(D + 1):.6f}")
    if (D + 1) ** min(Lmax, 6) <= 50000:
        mo = minimal_orphans(D, min(Lmax, 5))
        print(f"      minimal orphans up to length {min(Lmax, 5)}: {len(mo)}; shortest: {mo[:8]}")
