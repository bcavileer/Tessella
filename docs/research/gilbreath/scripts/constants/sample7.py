"""Sample random sign patterns at a given depth: fraction full-dimensional,
mean simplices per cone, mean seconds per cone, and a Monte Carlo estimate of c."""
import sys, random, time
from myci import pattern, rays_of, rank, triangulate

depth, N = int(sys.argv[1]), int(sys.argv[2])
random.seed(1)
n = depth + 1
nodes = depth * (depth + 1) // 2
feas = simp = nr = 0
t0 = time.time()
for _ in range(N):
    s = [random.choice((1, -1)) for _ in range(nodes)]
    cons, apex = pattern(depth, s)
    ineqs = cons + [[int(i == k) for k in range(n)] for i in range(n)]
    rays = rays_of(ineqs, n)
    if len(rays) >= n and rank(rays) == n:
        feas += 1
        nr += len(rays)
        simp += len(triangulate(tuple(range(len(rays))), ineqs, rays, n))
dt = time.time() - t0
print(f"depth {depth}: {N} samples of {2**nodes} patterns; full-dim {feas/N:.3f}; "
      f"rays/cone {nr/max(feas,1):.1f}; simplices/cone {simp/max(feas,1):.1f}; "
      f"{dt/N*1000:.2f} ms/pattern -> est. {dt/N*2**nodes/3600:.1f} core-hours total")
