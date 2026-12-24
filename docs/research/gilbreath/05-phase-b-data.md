# Gilbreath Phase B: published data and unmeasured obstruction growth

Dec 19, 2026 · Exported from the [working doc](https://claude.ai/artifact/AxXfWdKEeMXiwCEGoLuf75). See the [index](README.md) for status and caveats.

## Bottom line

- **Colonna and Plouffe published no raw data or code.** Their results are G values on a web page and in an arXiv note.
- **Open per-chunk data does exist, from newer runs:** spl3001 (10^16 to 10^17, MIT, JSON for each chunk, with per-row maxima and depth histograms), yygotm (to 10^13, Zenodo), a Raspberry Pi run (to 1.4 × 10^15, daily CSV), and Sponaugle (direct computation to 4 × 10^17, unit logs).
- **The verification frontier has moved far past 1.5 × 10^15.** A Lean-checked certificate (Dec 2026) covers all primes below 4 × 10^18. It builds on Sponaugle’s direct run to 2.4 × 10^17 and on the Chase–Hunter–Tao parentage lemma. This matters for our Phase A and Phase B scope.
- **The “unbroken range” result is a check to 10^9 by Perez Ibarra and Flores Rodriguez.** It’s in arXiv 2612.17568, Remark 10.4(a), and their programs are arXiv ancillary files.
- **I found no measurement of how Chase–Hunter–Tao obstruction blocks grow with depth on the primes**, neither long 0-runs nor shallow {0, d} runs. Every source either measures depth G only, or calls those two hypotheses open without numbers. The closest proxy is the 4 × 10^18 certificate’s parity windows (see below). This is the open, novel measurement.

## 1. Colonna (to 1.5 × 10^15) and Plouffe (to 10^14)

**Colonna** (CMAP, École polytechnique, with Delahaye). [Web page](https://www.lactamme.polytechnique.fr/Mosaic/descripteurs/Proth_Gilbreath_Conjecture.01.Ang.html). His record values of G(π(x)): 693 at 10^14 (Oct 2025), 800 at 10^15 (Jan 2026), 811 at 1.2125 × 10^15 (Feb 2026). He stopped at 1.5 × 10^15 on 18 Mar 2026. He used a homemade C program and C-shell scripts on 96 processors, with block overlaps taken from Odlyzko’s table. The only statistics are averages of G over 75 groups of 768 blocks, rising from 470 to 552 (“very very slowly”). There is no download, no code, and no run-length statistics.

**Plouffe**, [arXiv 2510.06688](http://plouffe.fr/articles/Verification%20of%20Gilbraith's%20conjecture%20up%20to%2010%5E14.pdf) (Oct 2025). He split the range into 320,495 slices of 10^7 primes, using primesieve and numpy.diff. Max G = 693. His main empirical claim: G tracks the largest gap M in a slice, with mean G/M = 0.83, and G/M > 1 in only 0.8% of slices (at most 1.20). He predicts G for 10^15 to 10^20 from known maximal gaps. He kept per-slice depth traces but published none. Granville’s dataset (arXiv 2607.04166) is likewise “available upon request” only.

## 2. Open data that does exist

| Source | Range | What is published | Useful for obstruction study? |
| --- | --- | --- | --- |
| [spl3001/gilbreath-gpu](https://github.com/spl3001/gilbreath-gpu) | 10^16 to 10^17 (plus 0 to 10^13) | `pc.jsonl.gz`: 9,000 chunks with depth, the max gap, **row\_max (largest entry in every row)**, gap histogram, block-depth histogram, and every block of depth ≥ 800. Also `deep_spot.py` for the depth at any single gap. MIT. | Partly. row\_max gives a depth profile of the deep wedge, but not run lengths. Its code computes full block triangles, so adding run-length counters is a small change. |
| [Sponaugle](https://sponaugle.com/math/gilbreath/) | all primes < 4 × 10^17 (13 Dec 2026), G = 1245 | Unit logs (24 files, 2.4M units of 10^11, hash-pinned). Median depth/max-gap ratio 0.86, 98% within 0.73 to 0.98. | Depth only. Cites CHT’s two failure modes with no numbers. |
| [Leszek1Matuszczyk/gilbreath-postep](https://github.com/Leszek1Matuszczyk/gilbreath-postep) | < 1.40 × 10^15 on a Raspberry Pi 5 | Daily history CSV, record depths, G(π(10^k)), which is OEIS [A393110](https://oeis.org/A393110). | Depth only. |
| [yygotm/gilbreath-verification](https://github.com/yygotm/gilbreath-verification) ([Zenodo](https://doi.org/10.5281/zenodo.23160565)) | < 10^13 | Code, all segment logs, Docker. | Depth only. |
| Delaveau, [gilbreath-cpu](https://github.com/lilian-miakito/gilbreath-cpu) | < 10^16 (G = 969) | Code on GitHub (not inspected). | Unknown. |
| [sudodotslashsteph/gilbreaths-wall-finite-proof-lean](https://github.com/sudodotslashsteph/gilbreaths-wall-finite-proof-lean) | < 4 × 10^18 | Lean 4.14 theorem plus an 887 MB shard release, all hashed. | **Yes, a parity proxy** (below). |

## 3. The “one unbroken range” observation (arXiv 2612.17568)

Perez Ibarra and Flores Rodriguez, *Gilbreath’s conjecture for a sieved random set: Granville’s model*, 10 Dec 2026. The “Granville” here is Andrew Granville’s random model, not Vincent Granville. Remark 10.4(a): for every n ≤ 50,847,532 (the odd primes up to 10^9), the last antidiagonal is complete in Muney’s sense. So the odd q that keep the new left-diagonal entry in {0, 1}, if put in place of the next prime, are **exactly** the q ≤ p\_{n+2} + 2σ\_n + 4, with no holes. Here σ\_n is the antidiagonal sum, and σ\_n/n ≈ 0.48 to 0.51 at seven sampled n. They kept 1024 rows, and row 1024 had no entry above 1, so the truncated check is rigorous. This confirms V. Granville’s Conjecture 5.1 (arXiv 2607.04166) up to 10^9. In their model the window is complete for all n > 20 in eight samples of 2 × 10^6 gaps. Programs are ancillary files on the arXiv version. Their Remark 11.1(c) says the CHT hypotheses of no long zero block and no long shallow {0, d} block “remain open” for the primes. They give no numbers on them.

**Open extension:** the completeness check stops at 10^9. Pushing it to 10^12 or beyond, and recording σ\_n/n and hole counts, is unclaimed.

## 4. Obstruction-block growth: what is measured

- **Chase–Hunter–Tao** ([arXiv 2607.08712](https://arxiv.org/abs/2607.08712)) state Theorem 1.6 (no large initial values, no zero block of length L, no shallow {0, d} block of length about R\_m ⇒ Gilbreath). Their only numerics are Monte Carlo values of c\_n. There are no prime-array block statistics. Comments on [Tao’s blog post](https://terrytao.wordpress.com/2026/07/11/gilbreaths-conjecture-a-cramer-random-model-and-a-deterministic-analysis/) add exact c\_4 to c\_6 (Ross, OEIS A397880 and A395556) and analytic bounds (Audigé), but no block measurements.
- **Ross’s note** ([parity note](https://michaelmross.github.io/gilbreath-parity-note.html)) is qualitative only.
- **ProofAtlas** ([collaboration page](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)) lists “E1a zero block” as an open task, with no executed computations.
- **Closest proxy, the 4 × 10^18 certificate.** Mod 2 the array is Rule 102, and at dyadic depth 2^k a cell’s parity is the XOR of two inputs 2^k apart. The certificate checks 7,484,453 windows of 64 consecutive cells at rows around 7.8 × 10^16 deep. Each window needs at least one odd cell, and the weakest had 12 odd cells out of 64. Every 0 is even, so this rules out zero runs of length 64 at those sampled positions. It is not a growth curve, and it ignores the {0, d} case with d even.
- **Not measured anywhere I found:**
  1. The longest 0-run in row i, as a function of i, over a prime range.
  2. The longest run in {0, d} for each d ≥ 2 by row, especially the CHT-relevant “shallow” case at depth i ≤ 2R\_m.
  3. How either scales against log N, or against CHT’s L ≈ log^{10} N and R\_m thresholds.
  4. The zero-run distribution of the Rule 102 parity triangle versus a random-bits baseline.
     — *Measured.* [Note 12](12-certificate-4e18.md) answers it at depth 2⁴³ by sampled 64-cell
     windows; [note 24](24-mod-four-census.md) answers it exhaustively in rows 1 to 4,096,
     graded by correlation order, with matched fair-bit controls. Both are nulls.

## 5. Suggested Phase B measurement

Fork spl3001’s CPU engine, or yygotm’s, which already computes the high-value triangular runs below large gaps and advances the rest by 1-bit XOR. Add per-row counters for the max 0-run and the max {0, d}-run. Run it to 10^12 or 10^13 on CPU (yygotm did 10^13 in about 19 min on 16 threads). Fit growth against row index and log N, and compare with the CHT thresholds and with a Cramér or Granville-model simulation. Separately, the parity-only 0-run statistics can go much further cheaply, using the certificate’s dyadic trick.

## Caveats

- I read repository READMEs, not code, and did not rerun any data. I did not open Delaveau’s repo or the Zenodo record 25119180 (“zero-triangle records in rotational XOR arrays”), which failed to load and may be relevant.
- Several of these projects are AI-assisted and not peer reviewed. The 2612.17568 paper says so itself.
