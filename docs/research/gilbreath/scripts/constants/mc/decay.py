"""Decay of c_i from mc.c output: i*c_i along i = 2^k, 2^k - 1 and 3*2^k, with fits.

python3 decay.py mc-output.txt [kmin]

For each family it fits, by weighted least squares over k >= kmin (default 6):
  log:   i c_i = a + b log2 i
  power: log(i c_i) = log a + e log i      (i c_i ~ a i^e)
  quad:  i c_i = a + b k + q k^2           (k = log2 i; q > 0 means faster than log)
and prints chi^2 per degree of freedom for each.
"""
import math, sys

path = sys.argv[1]; kmin = int(sys.argv[2]) if len(sys.argv) > 2 else 6
c = {}
for line in open(path):
    if line.startswith('#'): print(line.strip()); continue
    f = line.split(); c[int(f[0])] = (float(f[1]), float(f[2]))
D = max(c)

def wls(X, y, w):
    n = len(X[0]); A = [[sum(wi * xi[r] * xi[s] for wi, xi in zip(w, X)) for s in range(n)] for r in range(n)]
    b = [sum(wi * xi[r] * yi for wi, xi, yi in zip(w, X, y)) for r in range(n)]
    for i in range(n):  # Gauss-Jordan
        p = A[i][i]
        for j in range(n): A[i][j] /= p
        b[i] /= p
        for k in range(n):
            if k != i:
                m = A[k][i]
                for j in range(n): A[k][j] -= m * A[i][j]
                b[k] -= m * b[i]
    res = sum(wi * (yi - sum(bj * xj for bj, xj in zip(b, xi))) ** 2 for wi, xi, yi in zip(w, X, y))
    return b, res / max(1, len(y) - n)

fams = {'2^k': lambda k: 2 ** k, '2^k-1': lambda k: 2 ** k - 1, '3*2^k': lambda k: 3 * 2 ** k}
for name, g in fams.items():
    pts = [(k, g(k)) for k in range(1, 40) if g(k) <= D and g(k) >= 1]
    print(f"\n{name}:  i  i*c_i  stderr")
    for k, i in pts: print(f"  {i:6d}  {i * c[i][0]:8.4f}  {i * c[i][1]:.4f}")
    fit = [(k, i) for k, i in pts if k >= kmin]
    if len(fit) < 4: continue
    y = [i * c[i][0] for _, i in fit]; s = [i * c[i][1] for _, i in fit]; w = [1 / v ** 2 for v in s]
    kk = [math.log2(i) for _, i in fit]
    (a, b), chi = wls([[1, x] for x in kk], y, w)
    print(f"  log fit   i c_i = {a:.3f} + {b:.4f} log2 i        chi2/dof {chi:.1f}")
    ly = [math.log(v) for v in y]; lw = [(v / sv) ** 2 for v, sv in zip(y, s)]
    (la, e), chi2 = wls([[1, math.log(i)] for _, i in fit], ly, lw)
    print(f"  power fit i c_i = {math.exp(la):.3f} i^{e:.4f}            chi2/dof {chi2:.1f}")
    (a3, b3, q3), chi3 = wls([[1, x, x * x] for x in kk], y, w)
    print(f"  quad fit  i c_i = {a3:.3f} + {b3:.4f} k + {q3:.5f} k^2  chi2/dof {chi3:.1f}")
