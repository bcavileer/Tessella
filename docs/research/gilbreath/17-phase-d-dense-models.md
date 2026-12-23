# Phase D: dense random models

Simulations of 19 December 2026 with [`dense.c`](../../../workloads/gilbreath/phase-d/dense.c)
and [`fit.py`](../../../workloads/gilbreath/phase-d/fit.py).

## Question

[Note 10](10-phase-d-after-pr-154.md) left this open: truth-mines PR 154 shows Gilbreath can
fail infinitely often for an adversarial independent model with gaps about n/2, but for dense,
natural models PR 154's dominance trick does not apply. Does failure for natural models start at
linear growth at all, and where?

## Models and method

The top row a₁, a₂, … is independent with

- **unif(c)**: a_n uniform on {0, …, ⌊cn⌋};
- **geom(c)**: a_n geometric on {0, 1, …} with mean cn;
- **pow(α)**: a_n uniform on {0, …, ⌊n^α⌋};
- **gapc**: a_n = 1 + geometric with mean (log n)/2, a Cramér-type model of halved gaps.

Adding a_n updates the right diagonal of the triangle (D′₀ = a_n, D′_{k+1} = |D_k − D′_k|), and the
new last entry is the left-diagonal entry b_n. A **failure** at n is b_n ≥ 2. Per dyadic bin
[2ᵏ, 2ᵏ⁺¹) the program records the share of failing n, failure **episodes** (maximal runs of
consecutive failures), the number of seeds with any failure, and PR 154's **dominance** event
(a_n larger than the sum of the old right diagonal). The program agrees with a brute-force full
triangle in Python on two test cases (unif 0.5 and unif 4, N = 300: 0 and 19 failures each).

Runs: N = 32,768 with 200 seeds for two independent grids (seed bases 1 and 3), N = 65,536
with 100 seeds near the thresholds (seed base 2), and N = 131,072 with 200 seeds for two points.

## Results

### The per-bin burst probability

Failures come in bursts: a seed that fails once usually fails many times in the same stretch, so
counting failing n overstates how often something happens. The robust quantity is p_k(c), the
share of seeds with at least one failure in the dyadic bin [2ᵏ, 2ᵏ⁺¹). If p_k(c) stays bounded
away from 0 as k grows, bursts keep arriving in every bin and failures recur forever (the bins are
long and only weakly dependent). If p_k(c) → 0 fast enough, the model is eventually Gilbreath.

Second grid (N = 32,768, 200 seeds, seed base 3), seeds failing per bin, k = 8 … 14:

| model | 256 | 512 | 1k | 2k | 4k | 8k | 16k |
| --- | --- | --- | --- | --- | --- | --- | --- |
| unif 0.25 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| unif 0.5 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| unif 1 | 2 | 0 | 1 | 0 | 0 | 0 | 0 |
| unif 2 | 12 | 19 | 9 | 9 | 13 | 5 | 9 |
| unif 4 | 54 | 36 | 33 | 31 | 35 | 36 | 38 |
| geom 0.25 | 39 | 41 | 24 | 40 | 30 | 25 | 30 |
| geom 0.5 | 85 | 70 | 60 | 56 | 61 | 52 | 67 |
| geom 1 | 121 | 113 | 88 | 89 | 87 | 60 | 73 |
| geom 2 | 142 | 138 | 121 | 123 | 115 | 94 | 93 |
| geom 4 | 168 | 169 | 154 | 159 | 131 | 125 | 124 |
| pow 1.1 | 12 | 13 | 12 | 18 | 15 | 22 | 25 |

Near the thresholds (N = 65,536, 100 seeds, seed base 2), k = 8 … 15:

| model | 256 | 512 | 1k | 2k | 4k | 8k | 16k | 32k | last failure |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| geom 0.06 | 0 | 0 | 0 | 1 | 1 | 0 | 0 | 0 | 4,224 |
| geom 0.08 | 0 | 2 | 1 | 1 | 0 | 0 | 0 | 2 | 60,616 |
| geom 0.10 | 2 | 3 | 2 | 1 | 3 | 1 | 1 | 2 | 58,992 |
| geom 0.15 | 3 | 6 | 7 | 5 | 9 | 5 | 4 | 5 | 65,536 |
| unif 0.6 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 40 |
| unif 0.75 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 31 |
| unif 0.9 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 43 |
| unif 1.0 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 1,137 |
| unif 1.25 | 3 | 1 | 0 | 0 | 1 | 0 | 1 | 0 | 19,601 |
| unif 1.5 | 1 | 4 | 3 | 2 | 3 | 2 | 4 | 2 | 44,740 |

What the tables show:

- **Above a threshold, p_k(c) is roughly flat in k.** For unif 2 and 4, geom ≥ 0.1 and pow 1.1 the
  share of failing seeds per bin does not decay over seven to eight doublings (geom 1–4 drift down
  slowly, pow 1.1 drifts up). Within a failing bin the share of failing n decays like n^(−θ) with
  θ ≈ 0.3–0.5, so the total number of failures up to N grows like a power of N.
- **Below it, failures stop early.** unif(c) for c ≤ 0.9 has no failure after n = 43 in 100 seeds
  up to 65,536 (and unif 0.1 none at all up to 131,072). pow(α) for α ≤ 0.9 stops by n = 92, and the
  Cramér-type gapc model by n = 25.
- **Uniform gaps: transition between c ≈ 1 and 1.5.** unif 1 has a few bursts before n ≈ 1,100 and
  then none (in both grids, 300 seeds in total); unif 1.25 has sparse bursts up to 19,601; unif 1.5
  has bursts in every bin. Since unif(c) has mean cn/2, this is a mean gap of about 0.5–0.75 n.
- **Geometric gaps fail at much smaller c.** Bursts appear in every bin already at c = 0.1, and
  sporadically at 0.06–0.08. At N = 131,072 with 200 seeds, geom 0.1 still fails at n = 95,548. With
  only a few failing seeds per bin, whether p_k(c) stays positive for every c > 0 (rare failures
  forever) or vanishes below some c* cannot be decided from these runs.

### Dominance is not the mechanism

PR 154's mechanism (a_n beats the whole old right diagonal) accounts for 0.1–1.5% of failures in
every geometric run, under 1% for unif 2 and 4, and at most 10% of the handful of late failures in
unif 1. Failures in dense models come from somewhere else.

### What triggers a burst

Probes of 21 December, all with the same update rule and failure test. Failing seeds are counted
in a window after the event studied, with 120–200 seeds.

- **The upper tail does it.** geom(1) redrawn whenever a_n > T·n (geomcap) has, for n ≥ 1024 up to
  16,384 over 100 seeds, 14,788 failure episodes uncapped, 3,873 at T = 3, 849 at T = 2, 75 at
  T = 1.5 and none at T = 1 (last failure 655). A continuous exponential behaves like geom.
- **Not the current gap.** At the start of an episode, a_n/(cn) has the plain exponential
  distribution, and a burst is no more likely to start just after a local record of the gaps
  (a_n above every a_k with n/2 ≤ k < n) than at a random index. Bursts are delayed effects.
- **Deep contamination.** At every n ≥ 1024 the deep half of the new diagonal (depths n/2 to n − 1)
  either has all entries ≤ 1 or holds entries ≥ 19; values in between are rare. For geom 0.25
  and 0.5 every failure happens in the second state (1,659 and 6,779 failures, none in the
  first); for geom 1, 99.6% do. Failures happen in 3–7% of contaminated steps.
- **One outlier makes a scale-free burst.** On a background with no large gaps (uniform, or
  geometric capped at 2cn), a single gap a_M = X·M causes failures from M to about (2X − 1)·M
  (last failure at 1.25M, 2M, 3M for X = 1, 1.5, 2), and the share of seeds that fail does not
  depend on M (M = 1,024, 4,096, 16,384 give 33/20/8, 85/86/71 and 99/95/92 of 100 for
  X = 1, 1.5, 2 at uniform c = 0.25). The threshold X₀ grows with the background: about 0.75–1 at
  capped-geometric c = 0.05–0.1, about 2 at c = 0.25.
- **On a realistic background the outlier must beat the background's own maximum.** In uncapped
  geom 0.1, a fixed outlier X·M loses effect as M grows (seeds failing in (M, 3M] out of 160:
  X = 2 gives 109, 73, 37 and X = 3 gives 150, 133, 83 for M = 1,024, 4,096, 16,384). An outlier
  set to the maximum of a_k over M/2 ≤ k < M plus Y·cM has an effect independent of M
  (c = 0.1, Y = 4: 6, 6, 6; c = 0.25: 40–60 at M = 1,024 and 41–47 at 16,384, against a baseline of
  31–41 from the background itself).

Taken together: a burst needs a gap that stands out by a margin of order cn above the largest
gaps of the preceding stretch. For geometric gaps the maximum of the gaps in [n/2, n) is about
cn·ln n and exceeds the previous one by an exponential amount of mean about cn, so such events keep
occurring at a rate per dyadic bin that does not depend on n. That predicts a per-bin failure
probability p(c) > 0 for every c > 0, which is what the flat rows of the tables show: from these
runs p(0.5) ≈ 0.3, p(0.25) ≈ 0.12–0.2, p(0.1) ≈ 0.01–0.03, roughly 0.6·e^(−0.35/c). For uniform
gaps the maximum is pinned at cn and nothing stands out above it, and the contaminated share falls
with n (unif 2: 0.10 to 0.02, unif 1.5: 0.06 to 0.008, over bins 256 to 32,768); there failures
should stop for small c, as observed. This is a heuristic supported by the probes, not a proof:
the geom 0.25 rows also fit a slow decline (contaminated share 0.22 to 0.05 over the same bins),
and the range reached cannot tell a constant p(c) from one decaying like 1/log n.

### Echoes of one large gap (proved)

Put one large value V at column s of an arbitrary first row β. Then, as long as V is large enough,
the triangle splits exactly (`val_spike` in
[`GilbreathSpike.lean`](../../../proofs/Tessella/Proofs/Dynamics/GilbreathSpike.lean)): where
Pascal's triangle mod 2 over a 1 at column s has a 1, the entry is V minus a "small part", and
elsewhere it is the small part. The small part does not involve V: it starts from β with 0 at
column s and takes the absolute difference of the two entries above when they lie on the same side
of the Pascal skeleton, their sum when they lie on different sides. The proof is one induction,
using |x − y| = |(V − x) − (V − y)|. The hypothesis is that the small part stays at most V down to
the depth considered.

At column 0 this gives the echoes: the entry at depth t is V minus the small part whenever the
binary digits of s are among those of t (Lucas), for instance at t = s + 2^L when s < 2^L
(`spike_delayed_failure`). So one large gap returns to the left edge again and again, and each
return is a failure while V exceeds the small part there by 2, whatever the gaps at those later
times are.

What is not proved is how fast the small part grows. On a fair-coin 0/1 background it is about
half the depth (one spike of V = 2,000 at s = 1,000 gives failures exactly at the returns, with
values 1,517 at depth 1,000, 982 at 2,024 and 460 at 3,072, close to V − t/2, and none after
about 2V). The worst 0/1 background is larger and is treated in "The worst background" below;
the crude bound that ignores cancellation grows exponentially. Two consequences:

- With a 0/1 background, the first return already needs V above about half of s, which is the size
  of PR 154's dominance event. The echoes are delayed failures caused by a dominance-sized gap,
  not failures caused by smaller ones.
- In the dense models, 17–20% of geometric failures at n ≥ 1024 (40 seeds, N = 16,384, c = 0.25–1)
  lie at a return of an earlier dominance event whose excess over the old diagonal is at least
  half the distance travelled, against 0.03–0.4% of random indices; for unif 2 and 4 it is 5–7%.
  Most of the rest presumably come from large values that enter partway down the diagonal, which
  this count does not see. The split applies to any row (by `val_add`), but the obvious candidate,
  the largest entry so far of one of rows 0–47, is not it: 51–56% of geometric failures lie at a
  return of such an entry against 41% of random indices, and almost never with a value above a
  quarter of that entry. The sources are recent large entries, not record ones.

### The worst background

How large can the small part be on a 0/1 background, as a multiple of the depth? A universal
bound C·t would turn the split into a failure criterion that ignores the background: a spike
above C·t + 2 would fail at every return up to depth t. The answer is no for C below 3.2, and
perhaps for any C.

- *Exact maxima.* Over all 0/1 backgrounds and spike positions, the largest small part at depth i
  is i for i ≤ 11, i + 1 for 12–15, i again for 16–23 and i + 5 for 24–27 (ratio at most 1.21).
- *Explicit families.* With the spike at k = 2^m and ones at k + 1, 2k − 1, 2k, 3k − 1 and 3k,
  the small part at depth 3k, column 0, is exactly 5k − 4m for m = 4, …, 12, so the ratio tends to
  5/3. Annealing from this row returns it unchanged at depths 96 and 192. Searches over rows with
  ones next to multiples of a block length q find patterns that scale up: about 1.81 at depths
  7q and 2.05 at 15q (7,879 at depth 3,840), and 2.125 at depth 31·32 (2,108 at depth 992).
- *Annealing on the same grid* (23 December, ones only at cq − 1, cq, cq + 1, depth (2^m − 1)·q,
  each record re-evaluated by `family.c`) gives larger lower bounds:

  | depth | binary ones | q | small part | ratio |
  | ---: | ---: | ---: | ---: | ---: |
  | 248 | 5 | 8 | 537 | 2.17 |
  | 480 | 4 | 32 | 1,114 | 2.32 |
  | 496 | 5 | 16 | 1,318 | 2.66 |
  | 1,008 | 6 | 16 | 2,949 | 2.93 |
  | 2,016 | 6 | 32 | 6,450 | 3.20 |
  | 4,064 | 7 | 32 | 12,682 | 3.12 |

  The ratio keeps climbing, by about 0.3–0.6 per binary one up to six. The search itself stops
  converging beyond depth 2,000 or so (q = 8 finds 2.23 at depth 1,016 and 1.50 at 2,040,
  although its grid contains the q = 16 patterns), so the seven-ones row is a weak bound, not
  a sign of a plateau. The records show no visible regularity.
- *Powers of two.* At depths 32 to 256 that are powers of two, no search found a ratio above 1.

The ratio grows with the number of binary ones in the depth, and the reason is a restart, proved
as `smallPart_restart`: at a power of two 2^m beyond the spike, the row is again one spike over
a background, so the small part starts afresh from that row's small part, with the deficit
accumulated at the spike added on the skeleton. The small part at depth t is therefore a sum of
deficits over the binary digits of t, each taken over a new background. The new backgrounds are
not 0/1: in the 3k family, row 2k has deficit 2,047 and background entries up to 2,027 (k =
1,024), and the next k rows add 3,033. Whether the ratio is bounded is open. The lower bounds
now reach 3.20, and they grow steadily with the number of binary ones of the depth, which
points to unbounded growth (perhaps like log t), but no construction proves it and no upper
bound better than exponential is known.

For failures the relevant quantity is the small part itself, and a zero background gives zero,
so the worst case matters only for statements that must hold whatever the background.

### Below half the depth

For a lone spike, half the depth looks like a barrier. On every i.i.d. background tried, the mean
small part at the returns divided by the depth tends to 1/2: fair and biased 0/1 bits (weights
0.1 and 0.9), {1, 2}, {0, 1, 2}, {0, 1, 2, 3} and {0, 1, 2} with weight 0.1 on 1, all at
0.50 ± 0.01 by depth 8,192. {0, 2} gives 1, being twice the 0/1 case. So no background in this
family lets a gap below about half the distance travelled come back as a failure on its own.

The dense failures do get below it, and so need several large gaps at once. In geom 0.1
(40 seeds, N = 16,384), 42% of the failures at n ≥ 1024 have no earlier gap a_s ≥ 0.45 n among the
s routed to n (binary digits of s − 1 among those of n − 1), and a few have none above 0.2 n.
Uniform failures all have a routed gap ≥ 0.8 n.

The largest gap still has to be large. Capping geometric gaps at T·n leaves the following last
failure up to N = 65,536 (100 seeds):

| cap | c = 0.1 | c = 0.25 |
| --- | ---: | ---: |
| 0.5 n | 26 | 24 |
| 0.6 n | 208 | 40 |
| 0.7 n | 256 | 29 |
| 0.8 n | 15,692 | 2,104 |
| 1.0 n | 15,280 | 17,075 |
| none | 46,890 | |

So late failures need gaps of about 0.75 n, between PR 154's adversarial 1/2 and the uniform
threshold. A cap of 0.7 n combined with geometric bulk behaves like Chase–Hunter–Tao's regime as
far as these runs go. Cooperation among several gaps lowers the size each one needs, but not the
size of the largest.

## Reading

- For natural dense models, failure does start at linear growth. Uniform gaps on {0, …, ⌊cn⌋} show
  no late failures for c ≤ 0.9 and recurring bursts from c ≈ 1.5; geometric gaps with mean cn
  recur from c ≈ 0.1. Sublinear growth shows none. This matches the shape of Chase–Hunter–Tao
  Theorem 1.3 (independent gaps of size at most δn behave) and locates where natural models
  actually stop behaving.
- The mechanism is not dominance, so PR 154's proof idea does not transfer. A proof of failure for
  unif(2), say, needs a different argument.
- Tails matter as much as the growth rate: geometric gaps, with exponential tails, fail at about a
  tenth of the c where uniform gaps do (compared by mean gap: 0.1n against about 0.6n). The probes
  say why: bursts come from gaps that stand out above the recent maximum, which exponential tails
  keep producing at every scale and bounded ones do not.
- The likely answer to "does geom(c) fail for every c > 0" is yes, with a per-bin burst
  probability falling roughly like 0.6·e^(−0.35/c), so that at c = 0.05 bursts would be visible only
  with thousands of seeds. A proof would have to turn "an outlier of size X·n above the recent
  maximum causes a failure with probability bounded below" into a statement about the triangle.

## Limits

- Finite N: every "no failure" statement is up to the N stated. Bursts are rare near the threshold,
  so 100–200 seeds cannot pin c* precisely.
- Clustered failures make error bars from Poisson counts too small.
- Some runs overlapped by mistake (an older build of the same program with the same seeds), which only
  cost time; every output was checked for its header and completeness. The first grid's unif 0.25
  file was truncated; the second grid covers that point.

## Reproduce

    gcc -O3 -march=native -fopenmp workloads/gilbreath/phase-d/dense.c -o dense -lm
    ./dense geom 0.1 65536 100 2 > geom_0.1.txt
    python3 workloads/gilbreath/phase-d/fit.py geom_0.1.txt

The probes in "What triggers a burst" use
[`probe.c`](../../../workloads/gilbreath/phase-d/probe.c), which adds capped tails, a single
injected gap and counters for contamination, the deep-half maximum and local records:

    gcc -O3 -march=native -fopenmp workloads/gilbreath/phase-d/probe.c -o probe -lm
    ./probe geomcap 1 16384 100 7 1.5          # tail removed above 1.5 n
    ./probe geom 0.5 16384 40 101              # DEEPMAX, ONSETGAP, ONSETREC against NULLREC
    ./probe unif 2 65536 120 202               # contaminated share per bin
    ./probe inject 0.25 16384 100 7 1.5 4096   # one gap of 1.5 M at M = 4096
    ./probe injectu 0.1 49152 160 31 2 16384   # same on an uncapped geometric background
    ./probe injectr 0.1 49152 160 31 4 16384   # recent maximum plus 4 c M

The injection counts in the text were taken with N = 3M (uncapped and relative) or N = 4M.
The echo share is the `ECHO` and `NULLECHO` lines of the same program. The spike example and the
search for large small parts use [`spike.c`](../../../workloads/gilbreath/phase-d/spike.c) and
[`smallpart.c`](../../../workloads/gilbreath/phase-d/smallpart.c):

    gcc -O2 workloads/gilbreath/phase-d/spike.c -o spike
    ./spike 0 1000 2000 8000 1                 # one gap of 2,000 at 1,000 on fair coin bits
    gcc -O2 workloads/gilbreath/phase-d/smallpart.c -o smallpart
    ./smallpart 128 40 9

"The worst background" uses [`spmax.c`](../../../workloads/gilbreath/phase-d/spmax.c) for the
exact maxima and [`family.c`](../../../workloads/gilbreath/phase-d/family.c) for the families:

    gcc -O3 -fopenmp workloads/gilbreath/phase-d/spmax.c -o spmax
    ./spmax 27                                 # about 3 minutes on 20 threads
    gcc -O2 workloads/gilbreath/phase-d/family.c -o family
    ./family 3072 1024 1025 2047 2048 3071 3072   # 5,080 = 5k − 4 log₂ k

and [`structsearch.c`](../../../workloads/gilbreath/phase-d/structsearch.c) for the annealing
records (iterations 4,000,000 / (D/16 + 1), doubled above depth 2,016; pass the printed spike
column and ones to `family` to re-check):

    gcc -O3 -march=native -fopenmp workloads/gilbreath/phase-d/structsearch.c -o structsearch -lm
    ./structsearch 2016 32 40 31496            # 6,450, ratio 3.20, about 2 minutes on 20 threads

"Below half the depth" uses [`slope.c`](../../../workloads/gilbreath/phase-d/slope.c) and the
`ROUTEDMAX`/`NULLROUTED` lines and capped runs of `probe`:

    gcc -O2 workloads/gilbreath/phase-d/slope.c -o slope
    ./slope "0:0.5,1:0.5" 33 8192 8            # small part / depth per dyadic bin
    ./probe geom 0.1 16384 40 101              # ROUTEDMAX against NULLROUTED
    ./probe geomcap 0.1 65536 100 5 7          # cap T c n = 0.7 n
