# The parity triangle of the primes mod 4, graded by correlation order

Written 24 December 2026. A measurement, not a proof. It uses no Chase–Hunter–Tao band
bound, no Cramér estimate of the largest gap, and no completeness margin: the object is the
parity triangle of the primes mod 4, and the only input is one bit per prime.

## The object, and why it is exactly the right one

Row 0 is the word `c`, one bit per odd prime: `c_n = 1` when the (n+1)-st prime is 3 mod 4,
so `c_0` belongs to 3. Each later row is the exclusive or of neighbours. Two facts make this
the parity shadow of the half-gap triangle, and both are proved in Lean, in
[`GilbreathModFour.lean`](../../../proofs/Tessella/Proofs/Core/GilbreathModFour.lean):

- `halfGap_parity`: row *i* of the half-gap triangle agrees mod 2 with row *i + 1* here. So
  half-gap row *i* is, mod 2, a sum of `c_{j+k}` over the *k* whose binary digits are a
  subset of those of *i + 1* (Lucas), a correlation of **order 2^popcount(i+1)** among the
  residues mod 4.
- `halfGap_parity_two_point`: the rows `i = 2^m - 1` are the two-point rows, where a zero at
  column *j* says that the (j+1)-st and the (j+1+2^m)-st primes agree mod 4.

Note 15 states the two-point case in prose and uses it to argue the hypothesis is hard. The
grading by popcount is what this note adds: the band is **not uniformly hard**, and the rows
at the bottom of the grading are statements about two primes.

The census needs only the residues: no gaps, no bound on the largest gap. That is why it can
go past the 10¹³ where the gap-based scans stop.

## The program

[`phase-b/modfour.c`](../../../workloads/gilbreath/phase-b/modfour.c), built by
`make -C workloads/gilbreath modfour`. It sieves to `X`, keeps one bit per odd prime, advances
the triangle as bitsets, and for each row reports the number of ones, the run of zeros from
column 0, and the longest runs of zeros and of ones anywhere in the row, cut at the right
edge. `--random SEED` replaces row 0 with fair bits of the same length, as a control.
`--corr` reports instead the two-point count at **every** separation, not only the powers of
two the triangle's order-1 rows reach.

Checked against a brute force written from the definitions in
[`tests/reference.py`](../../../workloads/gilbreath/tests/reference.py), which shares no code
with it: six tests in
[`tests/test_modfour_reference.py`](../../../workloads/gilbreath/tests/test_modfour_reference.py),
covering the rows, the buckets, the correlations, the agreement between the two modes at the
powers of two, the two-point reading of those rows, and the run identity below.

## 1. The per-row zero run is fixed one row up

Row *r+1* is zero at column *j* exactly when row *r* is constant on `{j, j+1}`, so a zero run
of length *L* in row *r+1* is a *constant* run of length *L+1* in row *r*. Hence

> `zrun(r+1) = max(zrun(r), orun(r)) - 1`

holds exactly, away from the right edge, where `zrun` and `orun` are the longest runs of zeros
and of ones. Verified to 300 rows against the brute force.

This reorganizes the measurement. The longest zero run at a depth carries no information
beyond the rows above it: one long run at the top descends through the triangle, shrinking by
one per row, and shows up in many consecutive rows of many different popcounts. The only new
input at row *r* is `orun(r)`. Everything below is measured there, and the per-row excess is

> `oex = orun - ln(width) / ln(1/p)`,  `p = ones / width`,

the observed run less what independent bits of the row's **own density** would give. Matching
the density matters: half-gap row 0 carries the Lemke Oliver–Soundararajan bias, and at
X = 10⁹ its density of 0.5511 alone accounts for a longest one-run of 29.8 where fair bits give
25.6. Its observed run is 28. Measured against 1/2 that row looks anomalous; measured against
its own density it falls short.

## 2. No run excess at any correlation order

4,096 rows, every row measured in full.

| | rows | mean `oex` | max `orun` | max `oex` | order-1 mean `oex` |
| --- | --- | --- | --- | --- | --- |
| primes below 10⁹ (50,847,533) | 4,096 | −0.672 | 36 | +10.40 | +0.295 |
| fair bits, seed 1 | 4,096 | −0.679 | 38 | +12.40 | −0.677 |
| fair bits, seed 2 | 4,096 | −0.696 | 37 | +11.39 | −1.058 |
| fair bits, seed 3 | 4,096 | −0.663 | 37 | +11.42 | −1.677 |
| primes below 10¹⁰ (455,052,510) | 4,096 | −0.692 | 39 | +10.24 | −1.410 |
| fair bits, same length, seed 1 | 4,096 | −0.657 | 38 | +9.24 | −0.146 |

Per order at 10⁹ the mean `oex` runs −0.61 to −0.90 for orders 2 to 10, against −0.52 to −1.07
in the controls. The order-1 bucket holds only 13 rows, so its mean swings by about ±0.7
between runs: the +0.295 at 10⁹ is inside that, and at 10¹⁰ the same bucket reads −1.410 for the
primes against −0.146 for the control, the sign of the gap having flipped. Binning the rows by depth (0–15, 16–63, 64–255, 256–1023, 1024–4095) shows no drift
in the mean either, and the maximum grows only as the cell count does.

**So the run structure of the parity triangle matches matched-density fair bits at every
correlation order, to depth 4,096 and 4.5 × 10⁸ columns.** At 10⁹ the largest run anywhere was
36 against the controls' 37 to 38, with log₂ of the cell count 37.6; at 10¹⁰ it was 39, with
log₂ of the cell count 40.8.

This closes item 4 of note 05's "not measured" list at shallow depth. Note 12 answered the same
item at depth 2⁴³, by sampling 64-cell windows, and says explicitly that it "says nothing about
shallow rows". These are the shallow rows, exhaustively.

## 3. The two-point correlation decays like 1 / (r · log X)

With `--corr`, write `delta(r)` for the excess over 1/2 of the proportion of index pairs
`(n, n+r)` whose primes disagree mod 4. Scaled by the separation and by log X:

| separation | X = 10⁸ | X = 10⁹ | X = 10¹⁰ |
| --- | --- | --- | --- |
| r = 1 | 1.041 | 1.058 | 1.073 |
| r = 2 | 0.374 | 0.369 | 0.368 |
| 3–4 | 0.303 | 0.301 | 0.304 |
| 5–8 | 0.286 | 0.287 | 0.276 |
| 9–16 | 0.272 | 0.297 | 0.302 |
| 17–32 | 0.272 | 0.315 | 0.304 |
| 33–64 | 0.258 | 0.236 | 0.241 |
| 65–128 | 0.244 | 0.265 | 0.276 |
| 129–256 | 0.304 | 0.266 | 0.224 |
| 257–512 | | | 0.281 |

Entries are the band mean of `r · delta(r) · log X`. So

> `delta(r) ≈ c(r) / (r · log X)`, with `c(1) ≈ 1.05`, `c(2) ≈ 0.37`, and `c(r) ≈ 0.28 ± 0.03`
> flat for `3 ≤ r ≤ 512`.

Two separations are special and the rest are one constant. Since `delta(r) = -2 · cov(c_n,
c_{n+r})`, the covariance is **negative at every separation measured**: primes avoid repeating
their residue mod 4 not only next door, where Lemke Oliver and Soundararajan found it, but at
every index separation out to 512, with a strength that falls off as 1/r.

The r = 1 column is the known bias; what the census adds is the profile in r. On the X
dependence, over X = 10⁶ … 10¹⁰ the five values of `delta(1) · log X` are 1.038, 1.046, 1.041,
1.058, 1.073 and of `delta(1) · log X / log log X` are 0.395, 0.376, 0.357, 0.349, 0.342: the
first is flat to 3.4% and not monotone, the second falls monotonically by 13.5%. That favours
1/log X over log log X / log X on this range, but the first is itself creeping upward at the
top end, so a slowly growing factor is not excluded. **The claim here is the measurement, not
the functional form.**

## 4. The triangle erases the structure by about row 1,000

Mean `|p − 1/2|` per row, primes below 10⁹ against fair bits of the same length:

| rows | primes | fair bits | ratio |
| --- | --- | --- | --- |
| 0–15 | 5.30 × 10⁻³ | 4.42 × 10⁻⁵ | **120** |
| 16–63 | 2.90 × 10⁻⁴ | 5.74 × 10⁻⁵ | 5.1 |
| 64–255 | 1.11 × 10⁻⁴ | 5.99 × 10⁻⁵ | 1.9 |
| 256–1023 | 7.05 × 10⁻⁵ | 5.47 × 10⁻⁵ | 1.3 |
| 1024–4095 | 5.99 × 10⁻⁵ | 5.62 × 10⁻⁵ | 1.07 |

The mod-4 structure lives in the **density**, not in the runs, and only near the top: a factor
of 120 in the first 16 rows, under 2 by row 64, and gone by row 1,024. Note 12 found it erased
by depth 2⁴³; this narrows "erased by" to about a thousand rows. The deeper bands are limited
by the control, not by the primes, so a larger X would push the bound down further.

## A cross-check against the 4 × 10¹⁸ certificate

Note 12 measured, independently and at a range eight orders of magnitude higher, the variance
of the odd count in 64-cell windows of row 0: **13.02**, against 16 for fair bits. That number
is determined by the correlation profile,

> `Var(64) = 64 · p(1 − p) − Σ_{r=1}^{63} (64 − r) · delta(r)`.

Extrapolating the measured profile by 1/log X to the geometric mean of the certificate's window
range (3.2 × 10¹⁷ of 2.5 × 10¹⁶ … 4 × 10¹⁸) gives 13.069, 13.022 and 13.006 from X = 10⁸, 10⁹
and 10¹⁰. Three extrapolations across eight orders of magnitude, agreeing with an independent
measurement to 0.05 and with each other to 0.06. Note 12's low variance and short runs in row 0
are the 1/(r log X) profile, quantitatively.

## What this says about the band question, and what it does not

A real zero run of length *L* forces a parity zero run of length *L*, so the implication runs
the useful way: **if the parity zero runs in rows 1…W were all shorter than L, the band's
no-L-zeros condition would follow.** The census turns that half of the band question into a
statement about the primes mod 4 alone — no gaps, no gap bound, no model — and measures it to
hold with the fair-bit margin everywhere tested.

The sizing, which is arithmetic on the band formula and an extreme-value heuristic, not a
result: parity certifies no run of *L* zeros only for *L* above about log₂ of the cell count,
so for a band of W rows over S columns, *L* in the seventies rather than the *L* ≈ 12 note 15
works at. Take S = 3.46 × 10¹¹ (primes below 10¹³) and 2^M = 1,024, which covers every half-gap
all the way to 4 × 10¹⁸ by note 12's gap census. Then `W ≈ (3L+2)/7 · 8^M + M·K` at *L* = 74
gives W ≈ 3.4 × 10¹⁰, and W · S = 1.2 × 10²² cells has log₂ = 73.3, so *L* = 74 is a fixed
point. W sits a factor of ten under S. So the zero-run half of the band condition is
**self-consistently satisfiable at the parity level** — it is not where the difficulty sits,
and paying five or six times the *L* that note 15 uses costs less than the margin available.

Two limits are structural, and neither is soft.

1. **The {0, d} half is invisible.** Note 12 records it: parity cannot tell 0 from 2 or 4, so a
   `{0, d}` stretch with *d* even leaves no parity trace at all. Nothing here touches it, and
   the band question needs both conditions.
   - Added 24 Dec: the `d = 2` case of that condition is the hypothesis of a reduction, Yi Yu's
     conditional bound transfer — an eventual `{0, 2}` bound in any *one* interior column gives
     the head, with nothing assumed in between. It is column-wise where this corpus is row-wise,
     and its hypothesis is unproved. See [note 27](27-finite-mask-reduction.md).
2. **Parity is the whole of the cellwise information.** `cellwise_avatar_eq_parity`, proved in
   this repository, says parity is the only cellwise avatar of the difference step. So this
   census is not one probe among many: it is the complete *cellwise* probe, and its answer is
   that the cellwise content is exhausted by about row 1,000. An earlier version of this item
   said "the complete linear probe", which the theorem does not support — a functional of a
   whole row is not a cellwise map. Note 26 closes the linear forms separately and leaves the
   non-linear ones open.

And proving what the census measures is not easier than the band question. "Parity zero runs
stay below 70 over 10²¹ cells" is itself a statement about very many consecutive primes mod 4,
exactly the kind the open question says nothing known controls. The census relocates the
difficulty; it does not reduce it.

## Open work

- The `{0, d}` half needs a value-level probe, not a parity one. Mod 4 of the *entries* rather
  than mod 2 would separate 0 from 2; whether it has a usable step law is unexamined.
- The correlation constant 0.28 for r ≥ 3 is measured, not explained. A Hardy–Littlewood
  computation of `delta(r)` would say whether 0.28 and the special values at r = 1 and 2 come
  out of the singular series, and would be the test of whether anything here is new.
- The census stops at 4,096 rows and 10¹⁰. Both can go much further on one machine — the 10¹⁰
  census took 10 min 23 s on 20 threads at a peak of 111 MiB — and the density bands above are
  limited by the control, so a run at 10¹² would sharpen "erased by row 1,000".

## Commands

```bash
make -C workloads/gilbreath modfour
cd workloads/gilbreath
./modfour 10000000000 4096                   # the census
./modfour 10000000000 4096 --random 1        # matched fair-bit control
./modfour 10000000000 512 --corr             # the two-point profile
python3 -B -m unittest tests.test_modfour_reference
```

Outputs were not committed, per the repository's rule on run data.
