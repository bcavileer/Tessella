# Phase B: obstruction blocks on the primes to 10¹²

Measured 19–22 December 2026 with [`blocks.c`](../../../workloads/gilbreath/phase-b/blocks.c).

## Summary

The Gilbreath array of halved odd-prime gaps (the array Chase–Hunter–Tao use) was
scanned exhaustively for every odd prime below 10¹¹: 4,118,054,811 half-gaps, 512
rows, 26 minutes on 20 threads. Per checkpoint it records guido-91's quantities
H_s, B_s, D_s and window counts N_s(k). For every row it records the row
maximum, the longest run of zeros, and the longest {0, d} stretch for each dyadic
scale of d, the quantities in Theorem 1.6 (ii) and (iii). As far as we found, no
per-row measurement of (ii) and (iii) has been published. Perez Ibarra and Flores
Rodriguez (arXiv 2612.17568, Remark 11.1(c)) note that these hypotheses "remain
open" for the primes and give no numbers.

Findings:

1. **guido-91's table is reproduced exactly** at 10⁸, 10⁹ and 2 × 10⁹, and extended to 10¹¹.
2. **The window constant is not constant.** guido-91's N_s(k) ≈ C·s·2⁻ᵏ with C ≈ 12–13
   holds near s ≈ 10⁷–10⁸ only. At every fixed k, C(k) = N_s(k)·2ᵏ/s grows slowly
   with s, roughly linearly in log s. At s = 4.1 × 10⁹ it ranges from 28.9 (k = 1) to 13.3 (k = 20).
3. **Long zero runs and long {0, d} stretches stay short.** The longest zero run in any
   of the first 512 rows is 37 (rows 161, 384, 404 and 443). The longest {0, d} stretch at any scale is 32. Both are flat
   across depth, including rows past the collapse row where every entry is 0 or 1.
4. **Theorem 1.6 cannot apply at any height computed so far.** Its hypotheses (ii) and (iii)
   hold with huge margins. The binding constraint is the parameter conditions (1.6)–(1.8),
   which need N ≳ 2·C₁·L·32^M half-gaps. With the measured L and M and guido-91's C₁ = 17,
   that is about 10¹⁵ half-gaps at the current maximum gap, and because M grows with
   the height, the first height where the conditions can hold is near p ≈ 6 × 10¹⁹. That is
   above the 4 × 10¹⁸ verified range ([note 12](12-certificate-4e18.md)). With the constant
   C₁ = 6 of [note 20](20-deterministic-criterion.md) it is near p ≈ 2.2 × 10¹⁹, still above.
   Note 20 also proves a form with additive scales, which needs only N ≈ 6·L·M·8^M, and one
   with geometric windows, which needs N ≈ 3.43·L·8^M + M·K. Their parameter conditions can
   be met near p ≈ 10¹³ (M = 9) and near p ≈ 5 × 10¹⁰ (M = 8), inside the verified range; see
   the end of the threshold section below. A sharper Lemma 5.8 in note 20 brings the
   geometric form down to N ≈ (3L + 2)/7·8^M + M·K, met near p ≈ 6–10 × 10⁹ with M = 8.
5. **To 10¹² with 4,096 rows** the longest zero run in any row is 44, and past the collapse row
   the rows' longest runs match independent fair bits of the same width (mean 34.29 against
   34.46 predicted).

## Method

The top row is a_n = (p_{n+1} − p_n)/2 over the odd primes 3, 5, 7, … below X. Cell (i, j)
depends on a_j, …, a_{j+i}, so the prefix of s half-gaps holds the cells with j + i ≤ s − 1.
The program sieves the primes itself (segmented, OpenMP), stores the half-gaps as 16-bit
cells (8 GB for 10¹¹), and advances the triangle in column chunks of 16,384 with a
4,096-column warm-up overlap, updating each row in place.

Stretch semantics follow guido-91's `laboratorio/twoval.py` and `dens2.py`: a stretch is a
maximal run of a row with values in {0, d}, d ≥ 2, containing at least one d. The code is an
independent implementation, not derived from guido-91's.

Checks before any new number:

- A naive full-triangle reference mode (`--reference s R`) agrees with the fast path at
  s = 78,496 (H = 57, B = 16, D = 94, every window count equal). At s = 9,590 one window
  count differs by 1: the fast path credits a stretch that straddles the checkpoint in full.
- Results are identical for chunk widths 300, 5,000 and 100,000.
- No row ≥ 2 survives at row 511 (the program warns if one does), so 512 rows cover the
  whole collapse.

## Checkpoints

H_s is the largest half-gap, B_s the longest {0, d} stretch (with its row, d and 1-based
column), and D_s the collapse row, the first row with every entry at most 1.

| X | s | H_s | B_s | row | d | column | D_s |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 10⁷ | 664,577 | 77 | 22 | 13 | 2 | 241,773 | 134 |
| 10⁸ | 5,761,453 | 110 | 25 | 30 | 2 | 1,294,032 | 174 |
| 10⁹ | 50,847,532 | 141 | 30 | 55 | 2 | 49,829,830 | 247 |
| 2 × 10⁹ | 98,222,285 | 146 | 30 | 55 | 2 | 49,829,830 | 274 |
| 10¹⁰ | 455,052,509 | 177 | 30 | 55 | 2 | 49,829,830 | 328 |
| 10^10.5 | 1,367,199,809 | 228 | 32 | 21 | 3 | 1,240,079,706 | 400 |
| 10¹¹ | 4,118,054,811 | 232 | 32 | 21 | 3 | 1,240,079,706 | 416 |
| 10^11.5 | 12,431,880,458 | 257 | 34 | 11 | 2 | 8,110,713,287 | 462 |
| 10¹² | 37,607,912,016 | 270 | 36 | 120 | 6 | 21,645,177,053 | 480 |

The rows for 10⁸, 10⁹ and 2 × 10⁹ match guido-91's published table digit for digit.
guido-91's linear absorption bound B_s(H_s − 1) ≤ s − 1 holds with a wide margin
(32 × 231 = 7,392 at 10¹¹). D_s/H_s stays between 1.6 and 1.8.

## Window constant

C(k) = N_s(k)·2ᵏ/s, where N_s(k) counts the windows of length k inside a stretch that contain a d:

| s | k = 1 | 2 | 4 | 6 | 8 | 10 | 12 | 14 | 16 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 6.6 × 10⁵ | 18.97 | 16.48 | 13.50 | 12.10 | 11.33 | 10.72 | 10.02 | 9.17 | 8.18 |
| 5.8 × 10⁶ | 21.56 | 18.41 | 14.90 | 13.32 | 12.51 | 11.96 | 11.49 | 11.46 | 12.14 |
| 5.1 × 10⁷ | 24.10 | 20.34 | 16.31 | 14.49 | 13.51 | 12.87 | 12.40 | 12.12 | 12.04 |
| 4.6 × 10⁸ | 26.55 | 22.23 | 17.77 | 15.76 | 14.66 | 13.95 | 13.47 | 13.11 | 12.88 |
| 4.1 × 10⁹ | 28.91 | 24.07 | 19.22 | 17.01 | 15.78 | 14.98 | 14.40 | 13.96 | 13.63 |
| 1.2 × 10¹⁰ | 30.07 | 24.98 | 19.95 | 17.64 | 16.34 | 15.48 | 14.85 | 14.38 | 14.04 |
| 3.8 × 10¹⁰ | 31.21 | 25.88 | 20.67 | 18.26 | 16.89 | 15.98 | 15.30 | 14.79 | 14.39 |

For small k the column rises by about 1.2 per tripling of s, so about 1.1·ln s. At large k the
counts are small and noisy. The 2⁻ᵏ decay in k holds (successive ratios N_s(k+1)/N_s(k) are
0.42–0.50), but the prefactor drifts upward, so N_s(k) is better described as
(a + b log s)·s·2⁻ᵏ than as C·s·2⁻ᵏ. One plausible source is the slow growth of H_s: larger
gaps open more dyadic scales of d.

## Per-row maxima (Theorem 1.6 (ii) and (iii))

Selected rows over the full range to 10¹¹. "zero" is the longest run of zeros; class c holds
2^(c−1) < d ≤ 2^c, and each entry is the longest {0, d} stretch at that scale with its d.

| row | row max | zero | c = 1 | c = 2 | c = 3 | c = 4 | c = 5 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 220 | 4 | 12 (2) | 11 (3) | 10 (6) | 9 (9) | 8 (24) |
| 5 | 214 | 14 | 20 (2) | 18 (3) | 16 (7) | 15 (10) | 14 (26) |
| 21 | 198 | 31 | 31 (2) | 32 (3) | 27 (5) | 26 (9) | 24 (27) |
| 64 | 168 | 29 | 23 (2) | 25 (3) | 27 (5) | 29 (13) | 26 (19) |
| 128 | 135 | 33 | 20 (2) | 21 (3) | 22 (8) | 19 (10) | 17 (19) |
| 256 | 74 | 35 | 17 (2) | 14 (4) | 15 (5) | 16 (12) | 11 (21) |
| 350 | 30 | 33 | 6 (2) | 5 (3) | 6 (8) | 5 (15) | 6 (17) |
| 400 | 7 | 31 | 1 (2) | 3 (4) | 6 (7) | – | – |
| 416 | 1 | 33 | – | – | – | – | – |
| 511 | 1 | 36 | – | – | – | – | – |

Zero runs reach about 30 within 20 rows and then stay between 28 and 37, before and after the
collapse. {0, d} stretches peak near rows 10–30 at about 30 for every scale, then shrink as the
row maximum falls. Neither quantity grows with depth in a way that threatens the hypotheses.

## Extension to 10¹²

`blocks.c` now streams the half-gaps in superblocks of 10⁹ (checked against the whole-array
version at 2 × 10⁹ with 1 and with 6 superblocks: identical values, ties aside). The run below
10¹² (37,607,912,016 half-gaps, 512 rows) took 5.1 hours on 20 threads while sharing the machine
with the c₈ run.

- H_s = 270 (the gap of 540 after 738,832,927,927) and the collapse row D_s = 480, matching the
  antidiagonal run ([note 18](18-antidiagonal-completeness.md)), whose deepest row with an entry
  above 1 is 479.
- B_s rises from 32 to 36 (row 120, d = 6). The longest {0, d} stretch at any scale in 512 rows
  is 36.
- The longest zero run in 512 rows rises from 37 to **43**, at row 511, the last row kept, which
  is in the {0, 1} regime well past the collapse. The next longest are 41 (row 504) and 40 (rows
  142, 143, 446, 505). Zero runs grow slowly with height (35 below 10⁹, 37 below 10¹¹, 43
  below 10¹²), roughly like log of the number of half-gaps, as a random 0/1 row would.
- The window constant keeps drifting up at about the same rate per tripling (C(1) = 31.2 at
  s = 3.8 × 10¹⁰).

Selected rows below 10¹²:

| row | row max | zero | c = 1 | c = 2 | c = 3 | c = 4 | c = 5 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 267 | 4 | 12 (2) | 11 (3) | 10 (6) | 11 (10) | 8 (18) |
| 21 | 228 | 32 | 31 (2) | 32 (3) | 27 (5) | 26 (9) | 28 (23) |
| 64 | 193 | 35 | 30 (2) | 32 (3) | 27 (7) | 29 (13) | 27 (18) |
| 128 | 166 | 33 | 25 (2) | 27 (3) | 28 (6) | 24 (11) | 24 (20) |
| 256 | 106 | 35 | 20 (2) | 16 (3) | 17 (7) | 16 (13) | 15 (20) |
| 400 | 39 | 34 | 8 (2) | 6 (3) | 6 (5) | 9 (12) | 7 (18) |
| 450 | 17 | 36 | 3 (2) | 5 (3) | 6 (8) | 4 (16) | 2 (17) |
| 480 | 1 | 33 | – | – | – | – | – |
| 511 | 1 | 43 | – | – | – | – | – |

None of this changes the conclusion below: hypotheses (ii) and (iii) hold with large margins
and the parameter chain is what keeps Theorem 1.6 out of reach.

## Deeper rows above 10⁹ (pilot, 20 Dec)

The additive-scale form of Theorem 1.6 (note 20) makes (ii) over every row the open question,
so two bounded runs pushed the depth past 512 above 10⁹, with the same program:

| X | rows | half-gaps | time | longest zero run (row) | rows ≥ 2,048 | collapse row |
| --- | --- | --- | --- | --- | --- | --- |
| 4 × 10⁹ | 2,048 | 1.9 × 10⁸ | 204 s | 36 (1,476) | – | 322 |
| 10¹⁰ | 4,096 | 4.6 × 10⁸ | 936 s | 38 (1,394) | 38 (3,333) | 328 |

Past the collapse row every entry is 0 or 1 and the rows follow rule 102; their longest zero runs stay near the
values seen in the first 512 rows (35 below 10⁹, 37 below 10¹¹, 43 below 10¹²), and the mean
over rows 2,048–4,095 of each row's longest run is 28.1 below 10¹⁰. So in this range the longest
run grows with the width of the row, as for random 0/1 rows (about log₂ of the number of
positions), not with depth. B_s stays 30 (row 55, d = 2) at all three heights.

## 10¹¹ with 4,096 rows

Primes below 10¹¹ (4,118,054,811 half-gaps), 4,096 rows:

- Longest zero run 41 (row 1,316); 40 in rows 2,048 and deeper (row 3,787). Collapse row 416.
- Past the collapse row, the mean of each row's longest zero run over rows 2,048–4,095 is
  31.32 (28.11 below 10¹⁰). Independent fair bits give log₂ n − 1 + γ/ln 2 − 1/2 for a row of
  n entries: 31.27 and 28.09. The longest run grows with width, about 3.3 per factor of 10,
  not with depth.

## 10¹² with 4,096 rows (22 Dec)

Primes below 10¹² (37,607,912,016 half-gaps), 4,096 rows, run as 96 shards on AWS Batch with
the run profile [`deep-rows-1e12.json`](../../../workloads/gilbreath/runs/deep-rows-1e12.json). Four shards first
produced by a build without the window-count fix were rerun; the merge of the 96 fixed shards
was recomputed independently and is identical. Every checkpoint up to 10¹¹ and the 10¹¹ window
counts equal the 10¹¹ run, and rows 0–511 equal the 512-row run below 10¹².

- H_s = 270, B_s = 36 (row 120, d = 6), collapse row D_s = 480 (the last row with an entry
  above 1 is 479).
- Longest zero run in 4,096 rows: **44** (row 2,577), then 43 (rows 511, 1,062 and 2,578). By
  depth band, the mean of each row's longest run is 33.9 (rows 0–511), 34.5, 34.3, 34.3 and
  34.3 (rows 512–1,023, 1,024–2,047, 2,048–3,071 and 3,072–4,095), against 31.2–31.4 below
  10¹¹.
- Past the collapse the rows still look like independent fair bits of their width: the mean
  over rows 2,048–4,095 is 34.29, against 34.46 predicted for 3.76 × 10¹⁰ entries, and the
  maximum over those 2,048 rows, 44, is at the low end of the 44–46 predicted. The longest run
  grows by about 3 per factor of 10 in width and not with depth.

The window-count fix changed the intermediate N_s(k) lines by 9 to 85 windows each; the window
constants in the table above are unchanged to two decimals.

**For Theorem 1.6.** (ii) must hold on every row up to depth N − L. If deeper rows behave like
random bits, the longest run over R rows of width n is about log₂(n·R), so L ≈ 62–64 at the
geometric-window threshold of note 20 (M = 8, N ≈ 2–4 × 10⁹, p ≈ 5–9 × 10¹⁰), and with
L = K = 64 that threshold is N ≈ 3.7 × 10⁹, p ≈ 8.9 × 10¹⁰. That height is inside the range
scanned here, but only 4,096 of its roughly 3.7 × 10⁹ rows were measured. This is an
extrapolation, not a measurement.

## The whole triangle to 10⁹ (23 Dec)

The window form of the sharp criterion (`gilbreath_of_bands`, [note 20](20-deterministic-criterion.md))
asks for (ii) and (iii) only in the rows below W, at every height. Up to 10⁹ the window W for
M = 8 (about 3 × 10⁸) exceeds the number of half-gaps, so the band there is the whole
triangle. [`bandruns.c`](../../../workloads/gilbreath/phase-b/bandruns.c) records every zero run of
length at least 31 in every row of the whole triangle on the 50,847,532 half-gaps below 10⁹
(1.3 × 10¹⁵ cells, 50 minutes on 16 threads). Rows 0–299 are exact; past them every entry is
0 or 1 (checked), and the rows are advanced as bitsets under exclusive or. Its runs equal those
of a naive exact computation at X = 10⁶, 3 × 10⁶ and 10⁷ (51 runs at 10⁷), and do not depend on
the thread count.

Longest zero run in the triangle on the first s half-gaps (prefixes of the same scan):

| s | cells | log₂ cells | longest zero run | runs ≥ 40 |
| ---: | ---: | ---: | ---: | ---: |
| 160,794 | 1.3 × 10¹⁰ | 33.6 | 34 | 0 |
| 508,475 | 1.3 × 10¹¹ | 36.9 | 34 | 0 |
| 1,607,940 | 1.3 × 10¹² | 40.2 | 37 | 0 |
| 5,084,753 | 1.3 × 10¹³ | 43.6 | 41 | 3 |
| 16,079,401 | 1.3 × 10¹⁴ | 46.9 | 44 | 58 |
| 50,847,532 | 1.3 × 10¹⁵ | 50.2 | 49 | 535 |

The longest run is 49, at row 34,549,482. It sits 1–3 below log₂ of the cell count, so it
grows like 2·log₂ s, about 7 per factor of 10 in s. By depth it follows the cell count, not the
depth: the longest run is 35 in rows below 4,096, 41 and 39 in the next two octave bands, and
46, 47 and 49 in the three deepest bands, which hold almost all the cells.

The same scan over fair random bits in place of the half-gaps (two seeds, same s as the
primes below 10⁸) gives longest runs 42 and 43 and 172–264 runs of at least 35, against 41
and 203 for the primes. No difference from random bits shows up.

**{0, d} stretches.** A {0, d} stretch with d ≥ 2 needs an entry of at least 2, so it lies
above the collapse row (at most 480 below 10¹²). The 512-row scans therefore cover the whole
triangle: the longest stretch B_s is 22, 25, 30, 30, 32 and 36 at 10⁷, 10⁸, 10⁹, 10¹⁰, 10¹¹ and
10¹², about 3 per factor of 10 in x.

So through 10⁹ for zero runs, and through 10¹² for {0, d} stretches, both quantities grow
linearly in log x, as for random bits. The window theorem allows L and K to grow polylogarithmically,
so these measurements show no obstruction to its band hypotheses.

**What the deep band is.** Past the collapse row each entry equals its parity, and by
`val_mod_two` the parity triangle is the triangle over the half-gaps mod 2. The half-gap
(p_{n+1} − p_n)/2 is odd exactly when p_n and p_{n+1} lie in different classes mod 4, so with
c_n = 1 when p_n ≡ 3 (mod 4), row 0 mod 2 is c_n ⊕ c_{n+1}. The deep band is the exclusive-or
(Pascal mod 2) triangle over the residues mod 4 of the primes, shifted by one row. At depth
2^m − 1 the entry at column j is c_j ⊕ c_{j+2^m} (row 2^m of Pascal's triangle mod 2 has
ones only at its ends), so a zero run there of length L says that p_j and p_{j+2^m} are
congruent mod 4 for L consecutive j (primes indexed from p_0 = 3). Hypothesis (ii) in the band is
a statement about residues mod 4 of primes far apart in the sequence of primes. That is a
statement about patterns of many consecutive primes.

**Now proved in Lean** (24 Dec, `proofs/Tessella/Proofs/Core/GilbreathModFour.lean`, the 17th
audited research module). `primeClassMod4 n` is `c_n`, and

- `halfGap_mod_two`: a halved gap is odd exactly when its two primes differ mod 4;
- `halfGap_parity`: `val halfGap i j ≡ val primeClassMod4 (i + 1) j (mod 2)` — the paragraph
  above, as a theorem: the halved-gap parity triangle *is* the mod-4 word's exclusive-or triangle,
  shifted one row;
- `val_pow_two_mod_two`: for any sequence, `2^m` difference steps leave `a j + a (j + 2^m)` mod 2
  (the two middle terms repeat and cancel), which avoids Lucas entirely;
- `halfGap_parity_two_point`: hence row `2^m − 1` is `c_j ⊕ c_{j+2^m}`.

Checked numerically against a direct triangle over the primes to 3 × 10⁵ (25,995 gaps, rows to
255): the row-0 identity and every two-point row `m = 0 … 8` match exactly.

**The grading nobody has measured.** By `parity_val` and Lucas at 2
(`choose_mod_two_eq_one_iff`), row `i` is `⊕` over `k` whose binary digits lie inside those of
`i + 1`, of `c_{j+k}` — a correlation of order `2^popCount(i+1)` in the mod-4 word. The rows above
are exactly `popCount = 1`, the cheapest case. So the band is *not* uniformly hard: its difficulty
is graded by `popCount(i + 1)`, and only the low-order rows are within reach of any statement about
prime patterns. At the parity level the measurement needs only the residues mod 4 — one bit per
prime from a sieve, no gaps and no gap bound — so it can run far past the 10¹³ of the gap-based
scans.

**Measured, 24 Dec.** [Note 24](24-mod-four-census.md) runs that census to 4,096 rows over the
primes below 10¹⁰ (455,052,510 of them), with matched fair-bit controls. The answer is a null: once
each row's own density is matched, no correlation order shows any run excess. What does carry the
mod-4 structure is the row *density*, and only near the top — a factor of 120 over the control in
the first 16 rows, under 2 by row 64, gone by row 1,024. The two-point rows generalize to a
measured law, `delta(r) ≈ c(r) / (r · log X)` for the proportion of index pairs at separation `r`
whose primes disagree mod 4, with `c(r) ≈ 0.28` flat for `3 ≤ r ≤ 512`. Note 24 also records why
the zero-run half of the band condition is not the binding one, and why the `{0, d}` half is
invisible to parity.

Chase–Hunter–Tao note that (ii) and (iii)
"look difficult to establish rigorously, even if one assumes strong conjectures on the primes such
as the Hardy–Littlewood prime tuples conjecture", and the patterns here span up to W primes, far
beyond the fixed k of that conjecture.

## Why Theorem 1.6 does not reach the data

In guido-91's statement (`CHT/Enunciado.lean`, now restated against our sequence triangle in
`proofs/Tessella/Proofs/Core/GilbreathCHT.lean`) the hypotheses on N half-gaps are:

- (i) every entry ≤ 2^M,
- (ii) no L consecutive zeros in any row,
- (iii) no {0, d} block with 2^(M−m) < d ≤ 2^(M−m+1), depth ≤ 2R_{m−1} and length ≥ R_m − 3R_{m−1},

with R₀ ≥ C₁·L·8^M, R_m ≥ 4R_{m−1} and 2R_M + 2 ≤ N − N'.

(iii) asks for blocks of length at least about R₀ ≥ C₁·L·8^M, which is above 10⁸ for any
admissible parameters. The measured stretches are at most 32. (ii) needs L above the longest
zero run in every row up to depth N − L. The first 512 rows give L ≥ 37. A second 4,096-row run over the primes below 10⁹ (9 minutes)
shows that zero runs do not grow with depth in the {0, 1} regime: the longest is 35
(rows 300 and 723), and no row from 1,000 to 4,095 has a run longer than 34 (sampled rows sit at 23–27). Rows deeper than 4,096
and much longer rows were not measured, so L ≈ 40–70 is a realistic range, not a bound. The parameter chain forces N ≥ 2·4^M·C₁·L·8^M = 2·C₁·L·32^M.

| C₁ | M | L | smallest admissible N |
| --- | --- | --- | --- |
| 6 | 9 | 37 | 1.6 × 10¹⁶ |
| 6 | 10 | 37 | 5.0 × 10¹⁷ |
| 17 | 8 (H ≤ 256) | 37 | 1.4 × 10¹⁵ |
| 17 | 10 (H ≤ 1024) | 37 | 1.4 × 10¹⁸ |
| 100 | 8 | 37 | 8.1 × 10¹⁵ |
| 100 | 10 | 37 | 8.3 × 10¹⁸ |

Here M must satisfy 2^M ≥ H_s for the prefix itself, and H_s is half the largest gap. From the
maximal-gap records (Wikipedia's table, OEIS A005250/A002386, read 19 Dec 2026): the first gap
above 512 is 514 at p = 304,599,508,537, so M = 9 is needed from about 3 × 10¹¹; the first gap
above 1,024 is 1,132 at p = 1,693,182,318,746,371, so M = 10 from about 1.7 × 10¹⁵; and no gap
above 2,048 is known (the largest, 1,854, starts at about 1.01 × 10²⁰).

- For M = 9 the chain needs N ≥ 2·17·37·32⁹ ≈ 4.4 × 10¹⁶ half-gaps, that is p ≈ 1.7 × 10¹⁸,
  but M = 9 stops being enough at 1.7 × 10¹⁵.
- For M = 10 it needs N ≈ 1.4 × 10¹⁸ half-gaps, that is p ≈ 6 × 10¹⁹, where all known gaps are
  still below 2,048.

So with C₁ = 17 and L = 37 the conditions first become satisfiable near p ≈ 6 × 10¹⁹ (about
10²⁰ with L = 64, and about 4 × 10²⁰ with C₁ = 100).

With C₁ = 6, proved in [note 20](20-deterministic-criterion.md), M = 9 needs N ≥ 1.6 × 10¹⁶
half-gaps, p ≈ 6.4 × 10¹⁷, still past the 1.7 × 10¹⁵ where M = 9 stops being enough. M = 10
needs N ≥ 5.0 × 10¹⁷, p ≈ 2.2 × 10¹⁹ (3.9 × 10¹⁹ with L = 64). The threshold drops by a
factor of about 3 and stays above the 4 × 10¹⁸ verified range.

The 32^M comes from the paper's geometric scales R_m ≥ 4·R_{m−1}. Note 20's
`deterministic_criterion_uniform` replaces them with evenly spaced scales and needs only
N > 2^M(2L + 1) + M·(6·L·8^M + K + 10·L·2^M), with K the forbidden length of {0, d} blocks.
With M = 9, L = 37 and K = 37 that is N ≈ 2.7 × 10¹¹ half-gaps, p ≈ 7.7 × 10¹² (1.4 × 10¹³
with L = K = 64), where every half-gap is still at most 512. So the parameter conditions can
now be met inside the verified range. Hypotheses (ii) and (iii) would still have to hold over
the whole triangle on about 3 × 10¹¹ entries, which these scans do not reach (4,096 rows).
Note 20's geometric windows (`deterministic_criterion_geometric`) lower this to
N > 2^M(2L + 1) + M·K + (24·L·8^M + 140·L·2^M)/7: with M = 8 and L = K = 37 that is
N ≈ 2.1 × 10⁹, p ≈ 5.0 × 10¹⁰, where every half-gap is at most 256, so M = 8 is admissible. The
whole triangle there has about 2 × 10¹⁸ cells, of which the 4,096-row scans cover about 10⁻⁵.

The criterion is a structural theorem, not a tool that can certify any prefix within reach. That is consistent with how its authors present
it, but the threshold has not been quantified before as far as we found.

## Not done

- The antidiagonal completeness check is done to 10¹² ([note 18](18-antidiagonal-completeness.md)).

## Reproduce

    gcc -O3 -march=native -fopenmp workloads/gilbreath/phase-b/blocks.c -o blocks -lm
    ./blocks 100000000000 512 16384 10000000 31622777 100000000 316227766 \
        1000000000 2000000000 3162277660 10000000000 31622776602 100000000000 > blocks-1e11.txt

The whole-triangle zero runs (the random control adds `--random SEED`):

    gcc -O3 -march=native -fopenmp workloads/gilbreath/phase-b/bandruns.c -o bandruns -lm
    ./bandruns 1000000000 300 31 > bandruns-1e9.txt

The 4,096-row run below 10¹² is the shard-runner profile
[`deep-rows-1e12.json`](../../../workloads/gilbreath/runs/deep-rows-1e12.json). The one below
10¹¹ ran the same sharded scanner with X = 10¹¹, 4,096 rows and the first ten of those
checkpoints, in 24 shards.
