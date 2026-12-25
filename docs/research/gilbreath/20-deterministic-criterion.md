# The deterministic criterion in Lean

Written 20 December 2026. One module, `proofs/Tessella/Proofs/Core/GilbreathCriterion.lean`,
on top of the towers of [note 19](19-folds-and-towers.md). It is in the research axiom audit
(standard axioms only, with no `sorry` and no `native_decide`). The additive-scale form was
added the same day, the scale-dependent windows on 21 December, the sharper Lemma 5.8 on
23 December.

## What is proved

**Chase–Hunter–Tao Theorem 1.6** (arXiv 2607.08712), as `deterministic_criterion`, on the
sequence array `val e i j`. Take parameters M ≥ 1, L ≥ 1, N' < N and scales R₀, …, R_M with

- R₀ ≥ **6**·L·8^M, R_m ≥ 4·R_{m−1} for 1 ≤ m ≤ M, and 2·R_M < N − N',

and suppose the first N entries satisfy

- (i) e_j ≤ 2^M for j < N;
- (ii) no row holds L zeros in a row inside the triangle;
- (iii) for 1 ≤ m ≤ M and 2^(M−m) < d ≤ 2^(M−m+1), no block starting at column j ≥ N', at depth
  i ≤ 2·R_{m−1}, of length k ≥ R_m − 3·R_{m−1} with j + i + k ≤ N, is valued in {0, d}.

Then the bottom entry `val e (N − 1) 0` is 0 or 1.

The paper states it with R₀ ≥ 100·L·8^M; Arzeno's proof uses 100, guido-91's 17.

**Additive scales**, as `deterministic_criterion_gen`. The geometric condition
R_m ≥ 4·R_{m−1} is not needed. At scale m the proof looks for a tower inside a subtriangle
whose side is R_{m−1} in the paper. Any side S_m ≥ 6·L·8^M is enough for the pigeonhole on
the tower's floors, and the forbidden blocks only need length K_m with room left over. The
general statement takes three sequences R, S, K with

- S_m ≥ 6·L·8^M and R_{m−1} + S_m + K_m + 10·L·2^M ≤ R_m for 1 ≤ m ≤ M,
- 2^M·(2L + 1) < N − N' − R_M,

keeps (i) and (ii), and asks (iii) at depth i ≤ R_{m−1} + S_m for blocks of length k ≥ K_m.
`deterministic_criterion` is now its special case S_m = R_{m−1}, K_m = R_m − 3·R_{m−1}.

`deterministic_criterion_uniform` takes evenly spaced scales. With
Δ = 6·L·8^M + K + 10·L·2^M, it needs

- 2^M·(2L + 1) + M·Δ < N − N',

(i), (ii), and (iii) in the uniform form: no {0, d} block with 2 ≤ d ≤ 2^M, from column N'
on, at depth at most M·Δ, of length at least K. So N ≈ 6·L·M·8^M is enough, where the
geometric chain needs N ≈ 12·L·32^M. The 4^M factor becomes M.

**Scale-dependent windows**, as `deterministic_criterion_scaled` (added 21 December). At scale m
the large triangle has entries at most D = 2^(M−m+1), so a tower there has at most D/2 floors
(`Tower.height_le`: floors + d₀ ≤ D + 1, with d₀ > D/2) and Lemma 5.8 holds with D in place of
2^M. The window then needs only S_m ≥ 3·L·8^(M−m+1) and the margin is 10·L·2^(M−m+1):

- S_m ≥ 3·L·8^(M−m+1) and R_{m−1} + S_m + K_m + 10·L·2^(M−m+1) ≤ R_m for 1 ≤ m ≤ M,
- 2^M·(2L + 1) < N − N' − R_M,

with (i)–(iii) as in `deterministic_criterion_gen`. These hypotheses are weaker than those of
`deterministic_criterion_gen` (3·8^(M−m+1) ≤ 6·8^M and 2^(M−m+1) ≤ 2^M); that implication is
arithmetic and is not stated in Lean. The windows now shrink by
8 per scale, so they sum to less than (24/7)·L·8^M. `deterministic_criterion_geometric` takes
these windows with K_m = K. With Q = M·K + (24·L·8^M + 140·L·2^M)/7 it needs

- 2^M·(2L + 1) + Q < N − N',

(i), (ii), and (iii) in the uniform form at depth at most Q. So N ≈ 3.43·L·8^M + M·K is
enough: the factor M of the uniform form is gone, and the constant drops from 6 to 24/7.

**Sharper margin**, as `deterministic_criterion_sharp` and `deterministic_criterion_sharp_geometric`
(added 23 December). They rest on `goodBlock_small_or_huge_sharp`, a Lemma 5.8 with a smaller
margin; see "Where the constant comes from". With Z = 2^(M−m) the floor count at scale m, they
need

- S_m ≥ Z·(Z·((3L + 2)·Z + L) + L) = (3L + 2)·Z³ + L·Z² + L·Z (`sharpWindow L Z`) and
  R_{m−1} + S_m + K_m + 2·(2L + 1)·Z ≤ R_m for 1 ≤ m ≤ M,
- 2^M·(2L + 1) < N − N' − R_M,

with (i)–(iii) as before. The leading term of the window is (3L + 2)/8·8^(M−m+1), against
3L·8^(M−m+1), so it is about 8 times smaller once L is large. The margin is
(2L + 1)·2^(M−m+1), against 10L·2^(M−m+1). With K_m = K and
Q = M·K + (3(3L + 2)·8^M + 7L·4^M + 21(5L + 2)·2^M)/21 the geometric form needs

- 2^M·(2L + 1) + Q < N − N',

(i), (ii), and (iii) in the uniform form at depth at most Q. So N ≈ (3L + 2)/7·8^M + M·K, about
0.43·L·8^M, is enough, against 3.43·L·8^M.

**Window form**, as `window_entry_le_one`, `band_rows_le_one` and `gilbreath_of_bands` (added
23 December). The entry in row W − 1, column s depends only on e_s, …, e_{s+W−1}, so the sharp
geometric criterion applied to that window (via `val_shift_by`) bounds it by 1. `BandHyp e S M L K W`
collects the window hypotheses over the first S entries:

- 2^M·(2L + 1) + Q < W, with Q = `sharpDepth L K M`, the Q above;
- e_j ≤ 2^M for j < S;
- no L zeros in a row in rows i < W of the triangle on the first S entries;
- no {0, d} block (2 ≤ d ≤ 2^M) of length at least K at depth at most Q there.

Under it every entry at depth at least W − 1 of the triangle on the first S entries is 0 or 1
(a row bounded by 1 bounds every later row). `gilbreath_of_bands T₀` concludes Gilbreath's
conjecture from rows 0, …, T₀ − 1 of the halved-gap triangle starting with 0 or 1, and, for
every S > T₀, some M, L, K and W ≤ S with `BandHyp halfGap S M L K W`. The hypotheses then live
in a band of depth W ≈ (3L + 2)/7·8^M + M·K, polylogarithmic in S if the largest gaps are
(Cramér), against the whole triangle of depth S for the theorem applied directly. M must grow
with S (the first half-gap above 256 follows 304,599,508,537), and the windows starting near
column 0 are needed too, so verification of the first column alone does not replace them.
The argument is guido-91's "absorción local" (`ProthGilbreath/AbsorcionLocal.lean`, for his
linear-absorption bound) carried over to Theorem 1.6. Measurements of the band are in
[note 15](15-phase-b-obstruction-blocks.md), "The whole triangle to 10⁹".

**What the window form leaves open.** Three separate points.

- *The band cannot be shallow.* The window form works by forcing row W − 1 to be 0/1-valued,
  so any criterion of this kind needs W at least the collapse row D_s, the first row with
  every entry at most 1. Measured to 10¹², D_s is 1.6–1.8 times the largest half-gap H_s
  ([note 15](15-phase-b-obstruction-blocks.md)); one large value fades by about half a unit per
  row ([note 17](17-phase-d-dense-models.md)). So the band always spans a growing number of
  consecutive primes, about log² x under Cramér, and no statement about prime patterns of
  fixed size, Hardy–Littlewood included, reaches it.
- *Given a bound on gaps, the parameter budget is slack.* If the largest half-gap is
  O(log² S), then 8^M = O(log⁶ S) and W ≈ (3L + 2)/7·8^M + M·K stays below S for every L
  up to about S/log⁶ S, against zero runs of about 2·log₂ S measured on the primes (49 below
  10⁹). Hypothesis (i) is then the only one a gap bound settles.
- *A gap bound says nothing about zero runs.* Past the collapse row the band is the
  exclusive-or triangle of the half-gaps' parities, that is of the primes' residues mod 4
  (note 15, "What the deep band is"). Gap size does not constrain parity: halved gaps that
  are all equal to 2 have bounded gaps and a parity row of zeros, so zero runs of every length
  below it. So (ii) is independent of any gap bound and needs information on how the residues
  mod 4 of many consecutive primes are distributed.

The method does not look too strong: the zero runs of random bits are about log S long,
far inside the polylogarithmic allowance (and match the primes, note 15), and Chase–Hunter–Tao
prove Gilbreath almost surely for their Cramér model. What is missing is that behaviour for
the primes. This is the quantitative form of the paper's remark that (i) follows from Cramér's conjecture while
(ii) and (iii) "look difficult to establish rigorously, even if one assumes strong conjectures on
the primes such as the Hardy–Littlewood prime tuples conjecture".

**guido-91's form**, as two corollaries:

- `deterministic_criterion_seq`: the same conclusion from the three sequence hypotheses of
  `GilbreathCHT.lean` (`SeqNoLargeInitialValues`, `SeqNoLongZeroBlock`,
  `SeqNoShallowTwoValuedBlock`), with R₀ > 6·L·8^M.
- `deterministic_criterion_list`: guido-91's statement on a list `a` (his `arr`, columns from 1,
  his `NoLargeInitialValues`, `NoLongZeroBlock`, `NoShallowTwoValuedBlock`), concluding
  `arr a (a.length − 1) 1 ≤ 1`. Uses `prefixList_getD`: a list is the prefix of the sequence it
  defines.

guido-91's (iii) counts columns from 1 and stops one position short of the end of each row, so it
rules out fewer blocks than the form above. The corollary applies the theorem to R − 1, which
raises each length threshold R_m − 3R_{m−1} by 2. Every block the theorem's (iii) asks about then
contains one that guido-91's (iii) rules out. That costs the strict inequality on R₀. guido-91
also asks R to be strictly increasing with 2R_M + 2 ≤ N − N'; the corollaries keep the paper's
R_m ≥ 4R_{m−1} instead.

**The reduction to the halved gaps**, as an equivalence:

- `gilbreath_iff_halfGap_heads`: every row of the prime triangle after the first starts with 1
  if and only if every row of the triangle over g_n = (p_{n+2} − p_{n+1})/2 starts with 0 or 1.
- `primes_heads_iff_halfGap K`: the same row by row: rows 1, …, K + 1 of the prime triangle
  start with 1 exactly when rows 0, …, K − 1 over g start with 0 or 1.

Row 1 of the prime triangle is 1, 2g₀, 2g₁, … (`primes_row_one`), and the head of row t + 1 over
any q with q₀ = 1 and q_{j+1} = 2g_j is |head_t − 2·(head of row t over g)| (`head_step`, from
`val_shift` and `val_double`). guido-91's `gilbreath_of_halfGaps` proves the forward direction
on lists; the converse is new and costs one line, since |1 − 2x| = 1 forces x ≤ 1.

This reduction is unconditional. guido-91's `HalfGapsSatisfyCHT`, the hypothesis that the
halved gaps meet Theorem 1.6's conditions at every height, is open, and nothing here assumes it.

**Only parity commutes with the step**, as `cellwise_avatar_eq_parity`. See the next section.

## What a bridge to analytic machinery would have to be

The criterion leaves the conjecture resting on conditions about the primes that no current method
reaches (above). Two facts bear on what a different route would have to look like, and neither
uses the window bound, the largest gap, or antidiagonal completeness.

**The triangle is a linear form in the primes.** Each absolute difference is ±(x − y), so every
entry is a signed Pascal combination of the half-gaps, and the half-gaps telescope into primes:

    val e i n = ½·|Σ_j v_j·p_{n+j}|,  Σ_j v_j = 0,  v_j ≡ C(i+1, j) (mod 2),  |v_j| ≤ C(i+1, j),

where v is fixed by the signs taken along the triangle, by w(i, n) = ±(w(i−1, n+1) − w(i−1, n))
on the half-gaps and v_j = w_{j−1} − w_j on the primes. Gilbreath's conjecture then reads: for
every i the realized vector v satisfies Σ_j v_j·p_j ∈ {0, ±2}. No absolute value appears; the
whole map sits inside v. Checked for the first 130 head rows over the primes from 3, including
the coefficient sum, the parity pattern and the binomial bound.

The cancellation is almost total. At row 120, max_j |v_j| = 1.12·10¹⁵ and Σ_j |v_j| = 8.64·10¹⁵,
against max_j C(121, j) = 1.9·10³⁵, with the form itself at most 2. The realized coefficients
grow like 2^(0.4·i) (measured at rows 10, 20, 40, 80, 120), so the signs cancel about three
fifths of the binary digits of the binomials.

This is the one restatement that speaks the language of the circle method and the explicit
formula, which handle linear forms in primes. It is not a route. The vector v is itself a
function of the primes, since the signs are comparisons of earlier entries; the number of
variables grows with i; and the conjecture asks about one specific tuple of consecutive primes,
not about a count of solutions. The difficulty moves from the absolute value to the sign pattern,
which is where any further work on this reformulation belongs.

**Only parity commutes with the step.** A cellwise avatar turning one difference step into one
multiplication is a map f into an abelian group with f(|x − y|) = f(x)/f(y). There is exactly
one: f(n) = f(1)^n with f(1)² = 1, the parity character. Symmetry of |x − y| forces every value
into the 2-torsion, and the relation at y = 1 then fixes f. Proved as
`cellwise_avatar_eq_parity`. So no character of order above 2 can follow the map, which is why
the residues mod 4 of the primes are what the deep rows record (note 15, "What the deep band is").
The statement covers cellwise avatars, not functionals of a whole row; the linear forms are
settled separately in note 26, and the non-linear ones are open.

**Why heuristics do better than proofs here.** For independent X and Y,
E[cos θ|X − Y|] = |φ(θ)|² exactly, so on *laws* one step is multiplication of Fourier transforms,
with Bernoulli(½) as the fixed point. The step is analytic at the level of distributions and
nowhere else. What separates the two levels is the correlation between adjacent cells, which is
exactly what information about prime patterns over growing windows would have to supply.

**Four routes checked and dropped.**

- Strings of consecutive primes in one class mod 4 (Shiu; Maynard's dense clusters) would give
  long zero runs in the deep band unconditionally. They are far too short: strings reach about
  log log x, while to lie below the collapse row they would have to exceed D_s ≈ 1.7·H_s. Inside
  such a string every gap is divisible by 4, so the string itself raises the local collapse row
  above its own length.
  - Corrected 24 Dec: this comparison was stated against H_s ≈ log² x "under Cramér", and does
    not need Cramér or any gap conjecture. In a window of many consecutive primes near x the
    largest gap is at least the window's mean gap, about log x, so H_s ≳ log x and
    D_s ≳ 1.7 log x unconditionally — already far above log log x. The route is dead with no
    hypothesis attached, which is strictly stronger than what this bullet claimed.
- The Ducci halving trick, that an all-even row divides its whole subtriangle by 2, so a collapse
  would need only log₂ H rows, requires the parity row to be 2^m-periodic across the window.
  Parity that looks random never supplies that. The primes collapse by spike erosion instead,
  about half a unit per row (note 17), which is why D_s is linear in H_s and not logarithmic.
- A dynamical reformulation. The shift σ, which drops the first half-gap, commutes with the
  difference step T, since T(σx) = σ(Tx), so the triangle is an orbit: the entry in row i and
  column n is the left edge of T^i σ^n g. Quantified over shifts, the head condition is false:
  the halved gaps 3 and 1 at the primes 23, 29, 31 put 2 on the left edge at row 1, and any two
  consecutive half-gaps differing by more than 1 do the same. Gilbreath's conjecture is a
  statement about one column, which no invariant measure or limit along shifts can see. The
  correct statement over shifts is eventual, with a threshold growing with the local largest
  half-gap, and that threshold is the collapse row D_s. So the dynamical route arrives back at
  the collapse row, where the criterion already is.
- **An unconditional max-gap bound**, instead of Cramér, to make the band polylogarithmic. The
  window is cubic in the largest halved gap, and the deficit is a power of x rather than a
  technique. At x = 4 × 10^18, with S = π(x) ≈ 9.5 × 10^16 and L = 74, writing the largest gap
  as x^θ at this x and taking 2^M above its half:

  | Largest gap | θ | M | W = (3L+2)/7·8^M | W/S |
  |---|---|---|---|---|
  | real, 738 halved (note 12) | 0.17 | 10 | 3.4 × 10^10 | 3.6 × 10^-7 |
  | Cramér, log² x | 0.18 | 10 | 3.4 × 10^10 | 3.6 × 10^-7 |
  | unconditional, Baker–Harman–Pintz x^0.525 | 0.525 | 32 | 2.5 × 10^30 | 2.7 × 10^13 |
  | on RH, Cramér 1920's √x log x | 0.588 | 36 | 1.0 × 10^34 | 1.1 × 10^17 |
  | **needed for W ≤ S** | **0.29** | **≤ 17** | **7.2 × 10^16** | **0.76** |

  The θ column is a numerical exponent at this x, not a growth law: log² x has exponent tending
  to 0, and the real and Cramér rows agree only because 738 and 917 both sit under 2^10. The
  reduction needs a max-gap bound at exponent 0.29. The best known is 0.5 on RH, unimproved
  since Cramér 1920, and 0.525 unconditionally. So the gap between what the band needs and what
  is provable is a power of x, and closing it means improving prime-gap upper bounds, which is
  the one classical quantity the late-2026 harvest left untouched — nothing in Fortnow's
  `2026-results.md` improves a prime-gap upper bound, and the results there that touch primes
  (RH, GRH, ERH for Dedekind zeta) bound zeros, not gaps. Checked 24 Dec.

## Where the constant comes from

Status of each bound:

- R₀ ≥ 6·L·8^M for `deterministic_criterion`: proved in Lean.
- R₀ > 6·L·8^M (strict) for `deterministic_criterion_seq` and `deterministic_criterion_list`:
  proved in Lean; the strictness comes from the R − 1 shift above.
- C = 4 when M ≥ 2: hand-checked arithmetic below, not proved in Lean.
- Window 3·L·8^(M−m+1) at scale m for `deterministic_criterion_scaled`, total less than
  (24/7)·L·8^M for `deterministic_criterion_geometric`: proved in Lean. The 3 is the 6 below
  with one of the two factors 2^M replaced by the floor count D/2 = 2^(M−m).
- Window (3L + 2)·Z³ + L·Z² + L·Z with Z = 2^(M−m) for `deterministic_criterion_sharp`, total
  about (3L + 2)/7·8^M for `deterministic_criterion_sharp_geometric`: proved in Lean.
- R₀ ≥ `sharpWindow L 2^(M−1)` = (3L + 2)·8^(M−1) + L·4^(M−1) + L·2^(M−1) for
  `deterministic_criterion_sharp_scalefree`: proved in Lean (24 Dec). This is the sharper
  margin carried into the scale-free form, replacing 6·L·8^M. Its leading term is
  (3L + 2)/8·8^M, so the bound on R₀ falls by a factor rising from 6.86 (L = M = 1) through
  15.12 (L = 12, M = 8) to 16 as L grows — `sharpWindow L 2^(M−1)` ≤ (5L + 2)·8^(M−1) and
  48L/(3L + 2) → 16. `sharpWindow_le_six` proves the comparison, so the sharp scale-free form
  applies whenever `deterministic_criterion` does. The hypotheses are otherwise identical,
  including R_m ≥ 4·R_(m−1), which still makes N grow like 4^M·R₀; the geometric windows
  remain the better route to a small N.
- The same bound, strict, for `deterministic_criterion_sharp_seq` and
  `deterministic_criterion_sharp_list`: proved in Lean (24 Dec). Each is its unsharp counterpart
  with `deterministic_criterion_sharp_scalefree` in place of `deterministic_criterion`; the
  strictness comes from the same R − 1 shift. So the constant 6 is now gone from every
  scale-free form, including guido-91's.
- Step `sharpDelta L K M` = `sharpWindow L 2^(M−1)` + K + 2·(2L + 1)·2^(M−1) for
  `deterministic_criterion_sharp_uniform`: proved in Lean (24 Dec). Both terms of the uniform
  step fall — the window from 6·L·8^M to about (3L + 2)/8·8^M, and the margin from 10·L·2^M to
  (2L + 1)·2^M. At the witness parameters (M = 1, L = K = 12) the step is 124 where the original
  is 828, so the length the criterion needs falls from 878 to 174 against the witness's
  N − N' = 880: a margin of 2 becomes 706. Checked by `example` beside `witness2_bottom_zero`.

The constant enters only through Lemma 5.8 (good blocks are small or huge). A huge good block
of length ℓ forces iterating Lemma 5.7 r times, each step climbing at most 5·L·2^M + L rows, so
the block must satisfy ℓ ≥ (r + 1)(5·L·2^M + L) + L. Arzeno bounds r by 2^M and rounds the result
up to 100·L·4^M. Two observations give 6 instead:

- r = D_s − d_s + 1 with D_s = 2^(M−m+1) and d_s > 2^(M−m), so r ≤ 2^(M−m) ≤ 2^(M−1).
- With X = 2^M ≥ 2 and 2r ≤ X: 2·((r + 1)(5LX + L) + L) ≤ (X + 2)(5LX + L) + 2L
  = 5LX² + 11LX + 4L ≤ 12LX², since X ≥ 2.

The other places the constant appears need only C ≥ 3: the large triangle needs
2^M(2L + 1) < R_M, and the final step needs 10·L·2^M ≤ R_{m−1}, which follows from
6·L·8^M ≥ 12·L·2^M. M = 1 is the binding case: for M ≥ 2 (X ≥ 4) the same arithmetic gives
5LX² + 11LX + 4L ≤ 8LX², so C = 4 would do; that version is checked by hand, not in Lean.

**The sharper margin.** The margin 5·L·2^M comes from where the proof starts iterating Lemma 5.7.
It needs a point of value at least d_s whose gap to the good block exceeds r·L, and it finds one
with Lemma 5.2, whose radius D(2L + 1) ignores that the target value d_s is already above D/2.
Lemma 5.1 gives the radius (D − d_s + 1)(2L + 1) = r(2L + 1) (`coarse_monotonicity_sharp`).
With r ≤ Z, place the reference point at distance A = (2L + 1)Z from the block, at the row L
above the block's lowest row. Then the point found has

- 2·gap ≥ 2A − Z(2L + 1) = (2L + 1)Z > 2·r·L, so the iteration can run r steps;
- 2·gap ≤ 2A + Z(2L + 1) = (6L + 3)Z, so each step costs at most G + L rows with G = (3L + 2)Z.

`iterate_left_gen` and `iterate_right_gen` take the gap bound G as a parameter and need
r(G + L) rows, not (r + 1)(G + L). So a block longer than Z(G + L) + L = Z((3L + 2)Z + L) + L
that leaves more than A positions free at either end of its row gives a value above D, a
contradiction (`goodBlock_small_or_huge_sharp`). With Z = 2^(M−1) the threshold is about
(3/4)·L·4^M against 6·L·4^M, and the margin about L·2^M against 5·L·2^M. The tower
pigeonhole then needs Z floors times the threshold, which is `sharpWindow`.

**Effect on the threshold.** The paper's geometric chain forces N ≥ 2·C·L·32^M half-gaps. With
C = 6 and L = 37 it can first apply to the primes near p ≈ 2.2 × 10¹⁹, against 6 × 10¹⁹ with
C = 17 ([note 15](15-phase-b-obstruction-blocks.md)), above the 4 × 10¹⁸ verified range.

The uniform form needs only N > 2^M(2L + 1) + M·Δ, and the geometric-window forms
N > 2^M(2L + 1) + Q, with the Q of each. All half-gaps below 1.69 × 10¹⁵ are at most 512, so M = 9 is admissible
there; all are at most 256 below 3.0 × 10¹¹ (the first gap of 514 follows 304,599,508,537); and
the first gap of at least 258 is 282, after 436,273,009, so M = 7 is not admissible at the
heights below.

| M | L | K | smallest N (uniform) | p | smallest N (geometric windows) | p | smallest N (sharp geometric) | p |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 9 | 37 | 37 | 2.7 × 10¹¹ | 7.7 × 10¹² | 1.7 × 10¹⁰ | 4.4 × 10¹¹ | 2.2 × 10⁹ | 5.1 × 10¹⁰ |
| 9 | 64 | 64 | 4.6 × 10¹¹ | 1.4 × 10¹³ | 3.0 × 10¹⁰ | 7.7 × 10¹¹ | 3.7 × 10⁹ | 9.0 × 10¹⁰ |
| 8 | 37 | 37 | 3.0 × 10¹⁰ (M = 8 fails) | 7.8 × 10¹¹ | 2.1 × 10⁹ | 5.0 × 10¹⁰ | 2.7 × 10⁸ | 5.8 × 10⁹ |
| 8 | 44 | 64 | | | 2.5 × 10⁹ | 6.0 × 10¹⁰ | 3.2 × 10⁸ | 7.0 × 10⁹ |
| 8 | 64 | 64 | | | 3.7 × 10⁹ | 8.9 × 10¹⁰ | 4.7 × 10⁸ | 1.0 × 10¹⁰ |

Here p is the N-th prime, from p_N ≈ N(ln N + ln ln N − 1). The paper's geometric chain with
C = 6 needs N = 1.6 × 10¹⁶ at M = 9, where M = 9 is not admissible. So the parameter conditions
can now be met near p ≈ 6–10 × 10⁹, with M = 8, where the first geometric-window form needed
5 × 10¹⁰, the uniform form 10¹³ and the geometric chain 2.2 × 10¹⁹. M = 7 still fails: the sharp
form with L = K = 37 needs N ≈ 3.4 × 10⁷, so p ≈ 6.5 × 10⁸, past the half-gap 141 after
436,273,009.

That does not make the criterion a practical certificate. Its hypotheses (ii) and (iii) still
have to hold over the whole triangle on N ≈ 3–5 × 10⁸ entries, and checking (ii) row by row is
about N²/2 ≈ 4–11 × 10¹⁶ cell updates, against 1.5 × 10¹⁴ for the 4,096-row scan to 10¹².
The scans of note 15 cover the first 512 rows, and 4,096 rows below 10⁹; there zero runs reach 43 and {0, d} stretches 36 below 10¹². That supports
L ≈ 44–64 and K = 37–64 at this height without establishing them.

**How the max-gap exponent enters.** (i) needs 2^M at least the largest half-gap among the
first N entries. If the largest gap below x grows like x^θ, then 2^M is about N^θ. The
geometric chain needs N ≳ 32^M ≈ N^(5θ), so it can apply at every large height only if
θ < 1/5. The uniform form needs N ≳ M·8^M ≈ N^(3θ)·log N, and the geometric-window form
N ≳ 8^M ≈ N^(3θ), so θ < 1/3 is enough for either. What is known
or conjectured:

- unconditionally θ = 0.525 (Baker–Harman–Pintz, 2001);
- on the Riemann hypothesis, gaps are O(√x log x) (Cramér, 1920), so θ = 1/2;
- Cramér's conjecture, gaps O(log² x), gives every θ > 0.

So condition (i) is met at every large height under Cramér's conjecture, and no known theorem,
conditional on RH or not, is strong enough for either form. Excluding Landau–Siegel zeros
does not change this: it improves uniformity in arithmetic progressions, not the largest gap.
Conditions (ii) and (iii) are separate questions that no exponent bound touches.

## Provenance

The proof of Theorem 1.6 is ported from Leonardo Arzeno's `gilbreath-lean4` (Apache-2.0),
commit `ea8d7fc686fe9b05ca010d889e6d2b2839fe427a`, file `Gilbreath/CriterioDeterministico.lean`,
restated from his `E e i j` to `val e i j` and onto the tower layer of note 19.

| Here | Paper | Arzeno |
|------|-------|--------|
| `coarse_monotonicity_aux` | Lemma 5.1 | `lema_5_1` |
| `coarse_monotonicity` | Lemma 5.2 | `monotonicidade_grosseira` |
| `large_triangle` | Proposition 5.3 | `triangulo_grande` |
| `GoodBlock` | Definition 5.4 | `BlocoBom` |
| `extend_left`, `extend_right`, `extend_goodBlock` | (§5) | `extende_esq`, `extende_dir`, `extende_bloco_bom` |
| `goodBlock_disjoint`, `goodBlock_parent`, `goodBlock_child`, `goodBlock_descendant` | Lemma 5.5 | `blocoBom_disjunto`, `blocoBom_parentesco`, `blocoBom_filho`, `blocoBom_heranca` |
| `find_good_top`, `strict_monotonicity_left`, `strict_monotonicity_right` | Lemma 5.7 | `acha_topo_bom`, `monotonicidade_estrita_esq`, `monotonicidade_estrita_dir` |
| `iterate_left`, `iterate_right` | (§5) | `itera_esq`, `itera_dir` |
| `goodBlock_small_or_huge` | Lemma 5.8 | `bloco_pequeno_ou_enorme` (threshold 100, here 6) |
| `deterministic_criterion` | Theorem 1.6 | `teorema_1_6` (constant 100, here 6) |

Arzeno repairs a gap in the paper's proof of Lemma 5.7: the paper assumes the good block
containing p starts at p, and his proof anchors the block at p instead. guido-91 found the same
gap and weakened the conclusion to |j′ − j| ≤ L. The repair here is Arzeno's.

From guido-91's `proth-gilbreath-lean` (Apache-2.0), commit
`d15a02f9838327039476372569e95932d7c6e5a7`: the list definitions and hypotheses (already
restated in `GilbreathCHT.lean`) and the reduction `gilbreath_of_halfGaps`
(`CHT/Enunciado.lean`), restated on `val`. His Lemma 5.8 accounting (`good_huge_left`,
`good_huge_right`, constant 17) was not ported: the count above, on top of Arzeno's stronger
Lemma 5.7 (jp ≤ jp′ rather than |jp′ − jp| ≤ L), gives a smaller constant with less work.

**New here:** the constant 6; the additive scales (`deterministic_criterion_gen`,
`deterministic_criterion_uniform`), which drop the paper's R_m ≥ 4·R_{m−1}; the scale-dependent
windows (`deterministic_criterion_scaled`, `deterministic_criterion_geometric`), which drop the
factor M; the sharper margin in Lemma 5.8 (`goodBlock_small_or_huge_sharp`, from Lemma 5.1's
radius) and the criteria built on it (`deterministic_criterion_sharp`,
`deterministic_criterion_sharp_geometric`), which cut the windows by about 8; the sequence and
list corollaries, including the R − 1 shift that covers the
column-convention gap; the reduction as an equivalence, row by row; `val_shift` and
`val_double`; the window form (`window_entry_le_one`, `band_rows_le_one`, `gilbreath_of_bands`);
and `cellwise_avatar_eq_parity`.

## Not done

- Arzeno's probability layer (CHT Theorem 1.2) and Cramér–Granville modules, and guido-91's
  conditional modules (`ConjeturaX`, `Absorcion*`, `HalfGapsSatisfyCHT`) are not ported.
  **Corrected 24 Dec:** this bullet used to call the probability layer "out of scope". It is
  not — with the deterministic side closed it is the main track.
- `halfGap` is defined from `Nat.nth Nat.Prime`. The C scans of Phase B compute halved gaps with
  their own sieve, and no Lean theorem certifies those scans or links them to `halfGap`. The
  reduction is a statement about the primes, not a check of any computed range.
- ~~The sharper margin is not carried into the scale-free forms.~~ Done 24 Dec. Every form in
  the family now has a sharp counterpart: `deterministic_criterion_sharp` for `_gen`,
  `_sharp_scalefree` for `deterministic_criterion`, and `_sharp_uniform`, `_sharp_seq`,
  `_sharp_list` for the rest. The originals are kept beside them; `sharpWindow_le_six` proves
  each sharp form applies wherever its original does.
- In the sharp window, the 2 in 3L + 2 comes from the +1 in Lemma 5.1's radius r(2L + 1). The
  next constant to attack is the 3: one L is the gap the iteration needs, two are the radius.
  Each Lemma 5.7 step is charged the starting gap, although the gap only shrinks along the way.
  - Checked 24 Dec, and the shrink does **not** pay. `strict_monotonicity_left` concludes
    `jp ≤ jp' ≤ jp + L`, so the gap `jI − jp` is non-increasing but need not strictly decrease:
    `jp' = jp` is allowed, and the shrink is at most L per step. The row cost per step is
    `ip − ip' ≤ (jI − jp) + L`, the current gap plus L. So `r·(G + L)` in `iterate_left_gen` is
    tight for what that lemma guarantees, and charging each step its own gap instead buys
    nothing in the worst case. Even granting a shrink of 1 per step, Σ g_k ≥ rG − r²/2 with
    r ≤ Z and G = (3L + 2)Z, a relative saving of about 1/(6L + 4) — not a factor.
  - So the 3 lives in the radius upstream, not in the iteration. Reducing it means a better
    radius in Lemma 5.1/5.2 (`coarse_monotonicity_sharp`), which is where 2 of the 3 Ls come
    from, not a smarter accounting in `iterate_left_gen`/`iterate_right_gen`.
