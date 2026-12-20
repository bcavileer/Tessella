# Phase D3: prime models with Hardy–Littlewood correlations

Run 20 December 2026 with [`scripts/phase-d/models.c`](scripts/phase-d/models.c); raw output in
[`scripts/phase-d/data/models-1e9.txt`](scripts/phase-d/data/models-1e9.txt). The question:
do the correlations between prime gaps that the Hardy–Littlewood conjectures predict change
how the Gilbreath triangle behaves, compared with a model that has independent gaps?

## Models

Each source gives a set of "primes" below X = 10⁹. The top row is the halved gaps between
consecutive odd ones, as in note 15.

- **primes**: the primes.
- **Cramér**: 3, then each odd n ≥ 5 independently with probability 2/ln n (capped at 1).
  Restricting to odd n keeps every gap even, but residues mod 3 and higher are uncorrelated.
- **Granville, z**: the primes up to z, then each n > z that is coprime to every prime up to z,
  independently with probability ∏_{p ≤ z} p/(p − 1) / ln n (capped at 1). This keeps the
  correlations that come from the primes up to z: a gap of 6 is commoner than a gap of 2 or 4,
  as the Hardy–Littlewood singular series predicts. z = 3 and z = 19 were run.

For each run, over rows 0–1023 of the triangle on about 5.08 × 10⁷ half-gaps:

- H, the largest half-gap; the shares of odd half-gaps and of half-gaps divisible by 3;
- Z, the longest zero run in any row; B, the longest {0, d} stretch with d ≥ 2 (note 15's
  quantities);
- D, the collapse row, the first row whose entries are all at most 1;
- whether some row starts with an entry of 2 or more, which is a failure of Gilbreath's
  property for that sequence, and in which row.

## Results

| Source | runs | odd share | divisible by 3 | H | Z | B | D | failures |
|---|---|---|---|---|---|---|---|---|
| primes | 1 | 0.5511 | 0.4451 | 141 | 35 | 30 | 247 | none |
| Granville z = 19 | 18 | 0.5512 | 0.4450 | 156 (142–187) | 34 (31–37) | 28 (25–33) | 278 (243–364) | none |
| Granville z = 3 | 6 | 0.5377 | 0.4585 | 166 (159–174) | 33 (32–35) | 28 (26–32) | 301 (284–314) | 1 run, row 15 |
| Cramér | 11 | 0.5269 | 0.2981 | 172 (161–192) | 33 (31–38) | 28 (24–30) | 304 (266–364) | 5 runs, rows 4–11 |

Means over seeds, with the range in brackets. The primes' values agree with note 15
(H = 141, Z = 35 at row 300, D = 247 below 10⁹).

## Findings

1. **Granville's model with z = 19 reproduces the residue statistics of the half-gaps to four
   digits** (odd share 0.5512 against 0.5511, divisible by 3 0.4450 against 0.4451). Cramér's
   model misses both by a wide margin (0.527 and 0.298).
2. **The obstruction statistics do not see the correlations.** The longest zero run Z and the
   longest {0, d} stretch B are the same in all three models and on the primes, within the
   spread between seeds. These quantities, which Theorem 1.6's hypotheses (ii) and (iii)
   depend on, look generic for gap sequences of mean about ln n, not special to the primes.
3. **The collapse row follows the largest gap.** The primes collapse at row 247, at the low end
   of every model's range, and they also have the smallest largest half-gap (141, against 142 or
   more in every model run). Across Granville runs, D tends to be large when H is (H = 187 gives
   D = 364; H = 142–150 gives D = 250–280). Correlations enter only through the gap distribution.
4. **Failures happen only at the start.** Every failure is in rows 4–15, that is, within the
   first 16 half-gaps, where the models are crudest. No run fails past row 15 up to 10⁹. The
   z = 19 model never fails, but it is the primes themselves below 346: the probability is 1
   below e^5.85 ≈ 346, and the first composite coprime to all primes up to 19 is 23² = 529. So
   the zero failure count for z = 19 says nothing beyond the primes' own start.

So Hardy–Littlewood correlations, at least those from primes up to 19, change the residues of
the gaps but not the obstruction statistics or the Gilbreath behaviour past a short start. This
agrees with note 17, where the Cramér-type model `gapc` stopped failing by n = 25.

## Limits

- One height (10⁹), 1,024 rows and at most 18 seeds per model.
- Fixed z. Granville's model lets z grow with n; z = 19 is about ln n at this height but the
  correlations from primes between 19 and ln n are not modelled.
- The seeding in the first batch was faulty (each seed shifted one random stream by a draw, so
  the Cramér runs coincided); those runs were discarded and every run in the data file uses
  hashed seeds.
