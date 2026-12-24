# The 4 × 10^18 Gilbreath certificate: what it proves and what Phase B can use

Dec 19, 2026 · Exported from the [working doc](https://claude.ai/artifact/RvdfBntq1eMtn1e1QS4xBJ). See the [index](README.md) for status and caveats.

The Lean proof is sound but it is only the deduction step: every numerical fact about the primes enters as a hypothesis checked outside Lean. Its data holds only p mod 4, so it cannot measure zero or {0, d} blocks in the shallow rows Chase–Hunter–Tao care about. Its sampling method can.

## What the theorem is conditional on

`census_wall` says: for **any** sequence `a : Nat → Nat` satisfying the structure `Arithmetic completeCensus a`, the restored triangle has a 1 at the start of every row from 1 to 95,676,260,903,887,606. Lean never defines the primes or mentions them. The link “a j = (p\_j − 1)/2” is made only in the README. So the kernel checks the implication; every fact about the primes is a hypothesis vouched for by an outside program or publication.

| Hypothesis in `Arithmetic` | What it asserts | Who vouches for it |
| --- | --- | --- |
| `first` | a 0 = 1 (the prime 3) | Trivial |
| `early` | Normalized rows 1 to 1,199 start with a cell ≤ 1 | Sponaugle’s direct triangle computation, snapshot 10 Dec 2026; the repo only checks his 24 unit logs against pinned hashes |
| `oldCut` | Row 1,199 is entirely 0/1 through index 6,155,058,500,885,864 (primes below about 2.4 × 10^17). This is “depth ≤ 1,199 everywhere” | Sponaugle, same logs. This is the heaviest trusted input |
| `gaps` | Every half-gap through π(4 × 10^18) is between 1 and 738 | Oliveira e Silva–Herzog–Pardi gap census; script checks table digests |
| `launchGaps` | Half-gaps ≤ 624 through the launch diagonal (below 3 × 10^17) | Same census (max gap 1,248 there) |
| `witnesses` | Each of 7,484,453 parity words (64 cells at row n·2^43) is nonzero | This project: primecount ranks (re-audited with Deléglise–Rivat), primesieve residues, an independent C++ re-sieve, and a Python checker that evaluates each word two ways |
| `Cutoff` fields | Block counts and endpoint arithmetic | Kernel, by `decide` |

Kernel-checked: the parentage lemma (the max-height case of Chase–Hunter–Tao Lemma 3.8), the Rule 102 parity identity, the 2^k jump, and the 736-tier × 10,178-block induction. No Mathlib, no `native_decide`, axioms are `propext`, `Classical.choice`, `Quot.sound`.

Two weaker points worth naming. The rank of each of 10,800 neighborhoods matters (an off-by-one would misalign the 2^43 lattice), and only 34 ranks were re-counted with a second algorithm in the published spot check; the README says all were audited with Deléglise–Rivat during production. And `oldCut` is a depth claim over 6 × 10^15 positions that no one but Sponaugle has computed.

## What I re-checked here

- **Lean:** rebuilt all five modules with Lean 4.14.0 from the official release. `#print axioms census_wall` gives only the three standard axioms. A grep finds no `sorry`, `native_decide`, `axiom`, `implemented_by` or `extern`.
- **Data:** downloaded the 887 MB shard release. The zip digest matches the README, and all 10,800 shard digests match `SHARDS.SHA256SUMS`.
- **Windows:** my own script (not their checker) rebuilt all 7,484,453 parity words from the shards in about 1 minute on one core. None is empty, and the minimum weight is 12, as claimed.
- **Not re-checked:** the C++ re-sieve of residues (1.7 core-hours), prime ranks, and Sponaugle’s logs. So the residues themselves are taken on trust here.

Script: [`analyze.py`](../../../workloads/gilbreath/certificate/analyze.py).

## Deep parity windows look exactly like fair coin flips

Across all 7,484,453 windows (64 consecutive cells at rows 8.8 × 10^12 to 9.5 × 10^16), the parity pattern matches independent fair bits. The weakest window (12 odd cells) is what chance predicts: 1.7 windows at weight ≤ 12 were expected, 1 was seen. At these depths the cells are 0 or 1 in practice (depth is about 1,300), so an even run is a zero run.

| Statistic per 64-cell window | Deep windows (certificate) | Fair-coin baseline | Row 0: p mod 4 of 64 consecutive primes |
| --- | --- | --- | --- |
| Mean odd count | 31.9995 | 32 | 31.9996 |
| Variance of odd count | 16.01 | 16 | 13.02 |
| Mean longest even run | 5.357 | 5.356 | 5.002 |
| Variance of longest even run | 3.096 | 3.093 | 2.482 |
| Longest even run seen | 25 (in 7.5M) | about 25 expected | 28 (in 110M) |
| χ² vs baseline | weight 46.2 on 34 df (p ≈ 0.08); run 15.8 on 20 df (p ≈ 0.7) |  | far off |

The top row is not random: consecutive primes avoid repeating their residue mod 4 (the Lemke Oliver–Soundararajan bias), which shows as low variance and short runs. Rule 102 erases that bias completely by depth 2^43. Mean weight per depth band 2^0 to 2^13 (in units of 2^43 rows) stays at 32.0 ± 0.1 apart from the first few hundred windows.

For Phase B this answers item 4 of the “not measured” list (Rule 102 parity zero runs vs a random baseline), at depths no direct run reaches. It says nothing about shallow rows.

**The shallow rows, 24 Dec.** [Note 24](24-mod-four-census.md) measures rows 1 to 4,096 exhaustively over the primes below 10¹⁰, graded by correlation order, and finds the same null once each row's density is matched. It also explains the 13.02 above: the variance of a 64-cell window is fixed by the two-point profile, `Var(64) = 64·p(1−p) − Σ_{r<64} (64−r)·delta(r)`, and note 24's profile measured at 10⁸, 10⁹ and 10¹⁰, scaled to this range by 1/log X, predicts 13.069, 13.022 and 13.006. And it narrows “erased by depth 2⁴³” to about a thousand rows: the row density is 120 times the control's in the first 16 rows, under 2 by row 64, and at the control by row 1,024.

## What Phase B can take from it

The data cannot feed the zero-block or {0, d}-block growth curves; the method of sampling far-out prime neighborhoods can.

**Why the data falls short.** The shards store one bit per prime, p mod 4. That fixes parity, which is all the certificate needs. A zero block needs actual zeros, and in shallow rows (depth up to about 1,500, where Chase–Hunter–Tao’s obstructions live) cells take many even values, so parity cannot tell 0 from 2 or 4. The {0, d} case with d even is invisible to parity altogether.

**What does carry over.**

1. **Local windows suffice.** A cell at depth i depends only on i + 1 consecutive inputs. A run of 651,392 consecutive primes therefore gives the exact triangle to depth 1,500 over roughly 650,000 columns, enough to record the longest 0-run and {0, d}-run in each shallow row.
2. **Ready-made sample points.** Each shard header gives the lowest prime, the center prime and the exact rank of a 651,392-prime window. The 10,800 windows are evenly spaced by rank, from 2.5 × 10^16 to 4.0 × 10^18, each about 2.6 × 10^7 wide in value. Any segmented sieve (primesieve, or their MIT-licensed `sponaugle_resieve.cpp`) regenerates the actual gaps there; they report 0.6 s per window.
3. **Cost.** All 10,800 windows would take roughly 2 core-hours to sieve plus the shallow triangle per window (about 10^9 cell updates each). That adds a sampled curve from 2.5 × 10^16 to 4 × 10^18 to the exhaustive run planned to 10^13, taking log N from about 30 to about 43.
4. **A caveat on sampling.** Windows give typical behaviour and record highs only within the sample. The worst block in a range (the CHT hypothesis is about every block) still needs exhaustive coverage, so the samples complement the 10^13 run rather than replace it.

**The proof pattern itself** (caps lowered tier by tier using one odd witness per window) is a finite-range device. It does not touch the asymptotic open half of the problem, but it is a clean, small, Mathlib-free formalization of the CHT parentage lemma’s max-height case that a Phase D or E Lean effort could reuse.

## Sources

- [sudodotslashsteph/gilbreaths-wall-finite-proof-lean](https://github.com/sudodotslashsteph/gilbreaths-wall-finite-proof-lean): README, `lean/`, `tools/`, `certificate/`, and the [census-4e18-v1 release](https://github.com/sudodotslashsteph/gilbreaths-wall-finite-proof-lean/releases/tag/census-4e18-v1)
- [Chase, Hunter and Tao, arXiv 2607.08712](https://arxiv.org/abs/2607.08712)
- [Sponaugle’s Gilbreath verification](https://sponaugle.com/math/gilbreath/)
- [Phase B: published data and unmeasured obstruction growth](05-phase-b-data.md)

I did not find the Lean Zulip announcement thread in the public archive, so any discussion there is not reflected here.
