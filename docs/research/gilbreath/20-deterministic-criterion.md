# The deterministic criterion in Lean

Written 20 December 2026. One module, `proofs/Tessella/Proofs/Core/GilbreathCriterion.lean`,
on top of the towers of [note 19](19-folds-and-towers.md). It is in the research axiom audit:
1,187 theorems in 12 research modules, standard axioms only, with no `sorry` and no
`native_decide`.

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

## Where the constant comes from

Status of each bound:

- R₀ ≥ 6·L·8^M for `deterministic_criterion`: proved in Lean.
- R₀ > 6·L·8^M (strict) for `deterministic_criterion_seq` and `deterministic_criterion_list`:
  proved in Lean; the strictness comes from the R − 1 shift above.
- C = 4 when M ≥ 2: hand-checked arithmetic below, not proved in Lean.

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
Lowering it further would need a smaller margin than 5·L·2^M, which comes from the coarse
monotonicity radius; that was not tried.

**Effect on the threshold.** The parameter chain forces N ≥ 2·C·L·32^M half-gaps. With C = 6
and L = 37, Theorem 1.6 can first apply to the primes near p ≈ 2.2 × 10¹⁹, against
6 × 10¹⁹ with C = 17 ([note 15](15-phase-b-obstruction-blocks.md)). That is still above the
4 × 10¹⁸ verified range.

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

**New here:** the constant 6; the sequence and list corollaries, including the R − 1 shift that
covers the column-convention gap; the reduction as an equivalence, row by row; `val_shift` and
`val_double`.

## Not done

- Arzeno's probability layer (CHT Theorem 1.2) and Cramér–Granville modules, and guido-91's
  conditional modules (`ConjeturaX`, `Absorcion*`, `HalfGapsSatisfyCHT`) are out of scope.
- `halfGap` is defined from `Nat.nth Nat.Prime`. The C scans of Phase B compute halved gaps with
  their own sieve, and no Lean theorem certifies those scans or links them to `halfGap`. The
  reduction is a statement about the primes, not a check of any computed range.
- A constant below 6 would need a smaller margin in Lemma 5.8; see above.
