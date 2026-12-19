# Gilbreath research reading list

Dec 19, 2026 · Exported from the [working doc](https://claude.ai/artifact/AwB5TwbYn5fjXSNDiMKAgZ). See the [index](README.md) for status and caveats.

Sources for the research track in the [Lean plan for the Gilbreath pilot](02-lean-plan.md), grouped by its phases A to E. Every link below was opened and checked on 19 December 2026. Items marked *unreviewed* are preprints, repos or deposits that nobody has refereed.

## Five findings that change the plan

1. **Phase A’s main theorem is already formalized, twice.** I cloned and built [guido-91/proth-gilbreath-lean](https://github.com/guido-91/proth-gilbreath-lean): it compiles cleanly, and its Theorem 1.6 matches the paper and depends only on Lean’s three standard axioms (see the review below). A second, independent formalization, [LeonardoArzeno/gilbreath-lean4](https://github.com/LeonardoArzeno/gilbreath-lean4), claims Theorems 1.2, 1.3 and 1.6. Both found the same flaw in the paper’s proof of Lemma 5.7. Phase A can build on these instead of starting from scratch.
2. **Phase C’s first targets are taken.** Michael Ross has published exact rationals for c₄ (778959731701/1447295850000), c₅ and c₆, with certificates, in [michaelmross/Gilbreath](https://github.com/michaelmross/Gilbreath) and the Zenodo note [Empirical Structure of the Gilbreath Decay Constants](https://zenodo.org/records/21326026) (July 2026). Tao commented that they fit his Monte Carlo runs. Phase C can use them as a check and aim at c₇ and beyond, or at a Lean-verified value. *Unreviewed.*
3. **The verification record is now 1.5 × 10¹⁵, not 3.34 × 10¹¹.** [Jean-François Colonna](https://www.lactamme.polytechnique.fr/Mosaic/descripteurs/Proth_Gilbreath_Conjecture.01.Ang.html) (École polytechnique) verified the conjecture up to 1.5 × 10¹⁵ in March 2026, with G(π(10¹⁵)) = 800 rows needed. Simon Plouffe independently checked up to 10¹⁴ and got the same G(π(10¹⁴)) = 693. The plan’s Phase B paragraph should quote the new bound.
4. **The first paper building on Chase–Hunter–Tao extends it to Granville’s model.** [Perez Ibarra and Flores Rodriguez, arXiv 2612.17568](https://arxiv.org/abs/2612.17568) (10 December 2026) prove the Gilbreath analogue almost surely for a sieved random set (Banks’s version of Granville’s model), where gaps are not independent. This is the “right random model” question from Phase C, answered for one model. Not peer reviewed; notes from a full reading are below.
5. **Phase D1’s question has a whole paper on it.** [Leila Muney, arXiv 2606.23721](https://arxiv.org/abs/2606.23721) studies which next values keep a finite sequence Gilbreath, gives an exact criterion and an algorithm, and shows the set of valid values can have holes. That is a sharper version of “how many values of aₙ make the bottom entry 0 or 1”.

## Review of guido-91/proth-gilbreath-lean

Verdict: the headline theorem `cht_deterministic_criterion` is a genuine, machine-checked proof of the paper’s Theorem 1.6, with a statement that is never stronger than the paper’s. Reviewed 19 December 2026, at commit d15a02f (14 December 2026).

**What I ran.** I cloned the repo, installed Lean 4.24.0, pulled the Mathlib v4.24.0 build cache, and ran `lake build`. All 2,117 build steps passed with no errors. The repo’s axiom audit printed `[propext, Classical.choice, Quot.sound]` for every listed theorem, including `cht_deterministic_criterion`, `cht_criterion_17` and `gilbreath_reduction`. A search found no `sorry`, `admit`, new `axiom`, `native_decide` or `implemented_by` anywhere.

**Statement against the paper.** I compared `CHTHypotheses` (in `CHT/Enunciado.lean`) line by line with the paper’s Theorem 1.6 (arXiv v1, page 7):

| Paper | Lean | Effect |
| --- | --- | --- |
| (1.6) 1 < R₀ < … < R\_M < (N − N′)/2 | strictly increasing R, and 2R\_M + 2 ≤ N − N′ | Slightly stronger hypothesis, so a slightly weaker theorem: safe |
| (1.7) R\_m ≥ 4R\_{m−1} | same | Exact |
| (1.8) R₀ ≥ 100L·8^M, “for a sufficiently large absolute constant C₁” | R₀ ≥ 17·L·8^M | Weaker hypothesis than the literal 100, so a stronger theorem than the paper states |
| (i) aₙ ≤ 2^M | every entry of the list ≤ 2^M | Exact (the paper’s n = 0 is a typo) |
| (ii) no run of L zeros in the array | same index ranges | Exact; for L > N the Lean version adds a harmless extra condition |
| (iii) no shallow {0, d} block in the right part | same ranges for m, d, i, k, j | Exact |
| Conclusion a(N−1, 1) ∈ {0, 1} | `arr a (N - 1) 1 ≤ 1` | Exact |

The array is built from ordinary list definitions (`absDiff`, `diffList`, `diffIter` in `Basico.lean`), with no tricks.

**The Lemma 5.7 flaw is real.** In the paper’s proof, the block K is the first L + 1 entries of the ancestor block, which starts at the left end of the good block containing p, not at p. So the location p′ that attains the larger value can sit left of p, and the claimed j\_l(p) ≤ j\_l(p′) doesn’t follow. The paper’s Lemma 5.8 also has two typos (“<” for “>”, and “i(p) ≤ i(p)” in the second bullet of 5.7). guido-91 weakens the lemma to |j\_l(p′) − j\_l(p)| ≤ L and adjusts Lemma 5.8’s constants to 17·4^M·L and 3·2^M·L. Arzeno instead keeps the statement and changes the proof, anchoring K at p. The two repos found this independently.

**What it does not do.** It does not prove Gilbreath’s conjecture. `gilbreath_reduction` reduces it to an open hypothesis about the primes (`HalfGapsSatisfyCHT`: that halved prime gaps satisfy the criterion for every large N), plus a finite check. It does not formalize the random-model Theorem 1.3. The code is about 4,600 lines, with comments in Spanish, by one author, in four commits; nobody else has reviewed it.

**For the Tessella plan.** Two things carry over directly. It indexes the array as a list read with `getD`, like the pilot’s `row`, so a bridge lemma to the plan’s `val` array should be short. And its constant C₁ = 17 answers the plan’s open question about (1.8). It pins Lean and Mathlib v4.24.0, so check that against the version Tessella uses before importing anything.

**Not done.** I did not build Arzeno’s repo. It needs Lean 4.32 and a second Mathlib cache, and this environment blocked that step. Its statement of Theorem 1.6 (`teorema_1_6` in `Gilbreath/CriterioDeterministico.lean`) uses the literal constant 100 and otherwise matches the paper on a read-through.

To reproduce: `git clone https://github.com/guido-91/proth-gilbreath-lean`, then `lake exe cache get` and `lake build`. The axiom audit prints at the end of the build.

## Notes on arXiv 2612.17568 (Granville’s model)

Read in full (22 pages, v1, 10 December 2026).

- **Main results.** Theorem 1.1 is a general criterion: Gilbreath holds almost surely for the gaps of a random subset of any sieved set, if selection probabilities are comparable (H1), not too small (H2), enough indices sit near twin pairs (H3), and gaps are bounded (H4). Theorem 1.2 checks these for Banks’s version of Granville’s model from 2¹³ = 8192 on. Theorem 1.4 is stronger: eventually, the next gaps that keep the left diagonal in {0, 1} form a full interval \[0, σₙ + 1\], with σₙ ≥ c·n/log n.
- **Limits it states itself.** It does not cover Banks’s model starting at 3, sieve levels where q·log z isn’t small, or the primes. All constants are enormous and unoptimized.
- **Phase B data.** For the odd primes up to 10⁹ (50.8 million gaps), every right antidiagonal is complete in Muney’s sense. So the admissible next prime always forms an interval, of length about n (σₙ/n between 0.48 and 0.51). That is a strengthening of Gilbreath checked to 10⁹, and a concrete statistic Phase B can reproduce.
- **Phase D lead.** Remark 10.3 shows the bound aₙ ≤ δn in Chase–Hunter–Tao’s Theorem 1.3 can’t be pushed to δ = 1/2, and that 1/2 is where that mechanism stops. It cites a self-published Zenodo monograph by M. Nowicki for this; I’d treat that source with caution.
- **Erosion.** Remark 10.6 gives an exact identity: an entry equals the top-row value at the end of its “larger parent” path, minus the smaller parents along the way. For the primes, erosion runs at about 1/2 per row, consistent with Plouffe’s and Ross’s measurements. Useful for the book’s explanations.
- **How it was made.** The authors say Claude helped draft it and ran AI checking passes, and that no mathematician has refereed it. Sections 1.4, 2.1 and 10 were added after those passes.
- **References it adds** to this list: Arzeno’s Lean formalization ([Zenodo](https://zenodo.org/records/24897426)), and W. D. Banks, arXiv 2609.37434, for the model’s exact specification.

## Phase A · the deterministic criterion

- [Chase, Hunter, Tao, *Gilbreath’s conjecture: a Cramér random model and a deterministic analysis*, arXiv 2607.08712](https://arxiv.org/abs/2607.08712) (July 2026). The paper Phase A formalizes: Theorem 1.3 (random model), Theorem 1.6 (deterministic criterion), Remark 4.5 (growth threshold). [PDF](https://arxiv.org/pdf/2607.08712).
- [Tao’s blog post on the paper](https://terrytao.wordpress.com/2026/07/11/gilbreaths-conjecture-a-cramer-random-model-and-a-deterministic-analysis/) (11 July 2026). The clearest summary of the two failure scenarios. The comments hold most of the follow-up work: Ross’s exact constants, Audigé’s claimed explicit failure bound for the geometric model, and Welk’s experiments suggesting the row maximum erodes by about 1 per row. Comments are *unreviewed*.
- [guido-91/proth-gilbreath-lean](https://github.com/guido-91/proth-gilbreath-lean). The Lean formalization of Theorem 1.6, built and reviewed above. It also states the open hypothesis it reduces Gilbreath to: two-valued {0, d} windows of length k among halved prime gaps number O(s²/2ᵏ).
- [Zachary Chase, *A random analogue of Gilbreath’s conjecture*, Mathematische Annalen (2023)](https://link.springer.com/article/10.1007/s00208-023-02579-w), [arXiv 2005.00530](https://arxiv.org/abs/2005.00530). The predecessor whose Theorem 1 the new paper extends to f(n) = o(n). The tower and separation ideas start here.
- [A. M. Odlyzko, *Iterated absolute values of differences of consecutive primes*, Math. Comp. 61 (1993) 373–380](https://www.ams.org/journals/mcom/1993-61-203/S0025-5718-1993-1182247-7). The classic verification up to π(10¹³) and the heuristic for why the conjecture should hold. Its overlap table is still what later verifiers use.
- [Simon Plouffe, *Verification of the Proth–Gilbreath conjecture up to π(10¹⁴)*, arXiv 2510.06688](https://www.arxiv.org/pdf/2510.06688) (October 2025). Also discusses estimating how many rows it takes to reach a row of only 0s and 2s.
- [Colonna’s verification to 1.5 × 10¹⁵](https://www.lactamme.polytechnique.fr/Mosaic/descripteurs/Proth_Gilbreath_Conjecture.01.Ang.html). The current record, with method notes (overlapping blocks, deterministic Miller–Rabin, six machines).
- [ProofAtlas collaboration page](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/). An AI-run open workspace that has reduced a least counterexample to three cases; no formal results yet. Worth watching, not citing. Also: Leonardo Arzeno’s Lean 4 formalization of Theorems 1.2, 1.3 and 1.6, with Lean 4.32 and Mathlib v4.32 (GitHub LeonardoArzeno/gilbreath-lean4, Zenodo record 24897426, December 2026). It adds new almost-sure results for wheel-based Cramér–Granville models. I read it but did not build it.

## Phase B · measuring the obstructions

Zero blocks in the first row are runs of consecutive primes in arithmetic progression; {0, d} blocks deeper down are what the criterion forbids.

- [Dubner, Forbes, Lygeros, Mizony, Nelson, Zimmermann, *Ten consecutive primes in arithmetic progression*, Math. Comp. 71 (2002) 1323–1328](https://www.ams.org/journals/mcom/2002-71-239/S0025-5718-01-01374-6/home.html). The source of the record of 10. The coordinator’s note credited Toplic; the paper’s authors are as listed here.
- [Prime Pages: consecutive primes in arithmetic progression](https://t5k.org/top20/page.php?id=13) and the [OEIS wiki page](https://oeis.org/wiki/Consecutive_primes_in_arithmetic_progression). Current record tables, for checking whether 10 still stands.
- [Raffaele Salvia, *Pseudorandomness in 0’s and 2’s distribution in the iterated absolute differences of primes*, arXiv 1308.3113](https://arxiv.org/pdf/1308.3113) (2013). The closest prior measurement to Phase B: about 4.55 × 10⁸ entries, finds 0s and 2s balanced and pattern frequencies close to 2⁻ˡ. A baseline for the {0, 2} block statistics.
- guido-91’s lab data (in the repo above) measures the count of {0, d} windows as about C·s·2⁻ᵏ with C between 12 and 13 for s = 10⁷ and 5 × 10⁷. Phase B should reproduce this number first.
- [Oliveira e Silva, Herzog, Pardi, *Empirical verification of the even Goldbach conjecture and computation of prime gaps up to 4·10¹⁸*, Math. Comp. 83 (2014)](https://www.ams.org/journals/mcom/2014-83-288/S0025-5718-2013-02787-1), with the [author’s gap tables](https://sweet.ua.pt/tos/gaps.html). The authoritative maximal-gap data, which sets M in the criterion.
- [Thomas Nicely, *New maximal prime gaps and first occurrences*, Math. Comp. 68 (1999)](https://www.ams.org/journals/mcom/1999-68-227/S0025-5718-99-01065-0) and [his gap pages](https://faculty.lynchburg.edu/~nicely/gaps/gaps.html). The older first-occurrence tables.
- [Table of known maximal gaps (Prime Pages)](https://t5k.org/notes/GapsTable.html) and the [Prime Gap List project](https://primegap-list-project.github.io/prime-gap-record-data-fields). The live record lists.
- Tool: [primesieve](https://github.com/kimwalisch/primesieve). The standard fast segmented sieve, if Phase B grows past what the Lean sieve can reach.

## Phase C · the random model and its constants

- Harald Cramér, *On the order of magnitude of the difference between consecutive prime numbers*, Acta Arith. 2 (1936) 23–46 ([EuDML](https://eudml.org/doc/205441)). The original random model the paper names.
- Andrew Granville, *Harald Cramér and the distribution of prime numbers*, Scand. Actuar. J. 1995(1), 12–28. Shows Cramér’s model gets maximal gaps wrong by a constant factor and proposes the sieved refinement. I found no open copy; Banks–Ford–Tao below summarizes it.
- [Banks, Ford, Tao, *Large prime gaps and probabilistic models*, Inventiones (2023)](https://link.springer.com/content/pdf/10.1007/s00222-023-01199-0.pdf), [arXiv 1908.08613](https://arxiv.org/abs/1908.08613). The modern random model for gaps, and the “Banks specification” used by the December follow-up. The best single read on which model to trust.
- [Perez Ibarra, Flores Rodriguez, *Gilbreath’s conjecture for a sieved random set: Granville’s model*, arXiv 2612.17568](https://arxiv.org/abs/2612.17568). The Granville-model extension described above; adds a weighted tower lemma and a second-moment count.
- [Ross, *Empirical Structure of the Gilbreath Decay Constants*](https://zenodo.org/records/21326026) and [michaelmross/Gilbreath](https://github.com/michaelmross/Gilbreath). Exact c₄–c₆ by sign-cone decomposition (the same method the plan proposes), Monte Carlo to depth 8192, and a fit of cᵢ to the binary digit sum of i over i rather than plain 1/i. Ross reports OEIS entries A397880 and A395556; I did not open those.
- [Christian Tafula, *A note on the Cramér–Granville model*, arXiv 2512.16557](https://arxiv.org/pdf/2512.16557). Optional: a recent use of the same model with clean references.

## Phase D · slow-growing counterexamples and the growth threshold

- [David Eppstein, *Anti-Gilbreath sequences*](https://11011110.github.io/blog/2011/02/20/anti-gilbreath-sequences.html) (2011). For any unbounded increasing f(n) ≥ 2, there is a sequence with gaps at most f(n) that fails infinitely often. So slow growth alone can’t force the pattern, which is why the open question is about random models.
- [Leila Muney, *Holes in valid-extension sets of finite Gilbreath sequences*, arXiv 2606.23721](https://arxiv.org/abs/2606.23721) (v2 July 2026). Exact criterion for which next values keep a sequence Gilbreath, an interval-completeness theorem (Theorem 20), the first hole at (2, 3, 5, 9, 15), and counts through length 11. Directly feeds D1 and D2.
- [Killgrove and Ralston, *On a conjecture concerning the primes*, Math. Tables Aids Comput. 13 (1959)](https://www.ams.org/journals/mcom/1959-13-066/S0025-5718-1959-0106209-3/). The first large computation, and the early observation that the property depends on small gaps rather than primality.
- [Richard K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer 2004](https://link.springer.com/book/9780387208602), problem A10. The standard survey entry with the older references (Proth 1878, Gilbreath, Croft).
- [Bhat, Cobeli, Zaharescu, *Filtered rays over iterated absolute differences on layers of integers*, arXiv 2309.03922](https://arxiv.org/abs/2309.03922). Shows any integer sequence can be realized on the even positions of the left edge: another family of designed counterexamples.

## Phase E · the cellular-automaton layer

- [Petr Kůrka, *Languages, equicontinuity and attractors in cellular automata*, Ergodic Theory Dynam. Systems 17 (1997)](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/languages-equicontinuity-and-attractors-in-cellular-automata/6ECF8483F6929A38EC4055BEE121E3F3). The source of blocking words and the equicontinuity classification for finite alphabets.
- [Martin, Odlyzko, Wolfram, *Algebraic properties of cellular automata*, Comm. Math. Phys. 93 (1984) 219–258](https://projecteuclid.org/download/pdf_1/euclid.cmp/1103941718). Additive (linear) automata like rule 90 over polynomials mod 2: the algebra behind E3’s parity factor map and Sierpinski’s triangle.
- [Blanchard and Tisseur, *Some properties of cellular automata with equicontinuity points*, arXiv math/0312137](https://arxiv.org/abs/math/0312137). Follow-on results on automata with equicontinuity points, useful for E4.
- [Audouard and Theyssier, *On Kůrka’s dichotomy for cellular automata on groups*, arXiv 2602.20623](https://arxiv.org/abs/2602.20623) (February 2026). Kůrka’s dichotomy holds on virtually-ℤ groups but fails on free groups. Important for the hand-off to tilings: it says which neighbourhood structures keep the theory.
- [Bhat, Cobeli, Zaharescu, *On quasi-periodicity in Proth–Gilbreath triangles*, arXiv 2307.11776](https://arxiv.org/abs/2307.11776). Binary Gilbreath rows as power series over 𝔽₂, fixed points of the operator, and a conjecture that rays of the prime triangle mod 4 are half 0s and half 2s. The nearest existing work to E2–E3.

## Lower priority or unvetted

These turned up in searches. Skim only if a specific question needs them.

- [Vincent Granville, *Piercing Gilbreath’s conjecture*, arXiv 2607.04166](https://arxiv.org/abs/2607.04166) (cs.CR). Sieving ideas plus applications to fraud detection; mentions cellular automata. Not the same Granville as the 1995 paper.
- [T. Agama, *On the gap sequence and the Gilbreath conjecture*, arXiv 2104.05258](https://arxiv.org/pdf/2104.05258). A reformulation, no new results.
- [Vic Sadownik, *Diagonal compensation in Gilbreath’s conjecture*](https://zenodo.org/records/25238192) (Zenodo, December 2026). Builds on Muney’s Theorem 20; finite certificate to 10⁹. Self-published.
- John D. Cook’s blog post “Progress on Gilbreath’s conjecture” (12 July 2026) and Tao’s follow-up “Visualizing the Gilbreath expectation sequence” (14 July 2026): popular summaries, useful for the book’s framing.

## Suggested reading order

1. Chase–Hunter–Tao sections 1, 3 and 5, with Tao’s post beside it.
2. The guido-91 repo, to decide how Phase A starts.
3. Muney and Eppstein for D; Ross for C.
4. Kůrka and Martin–Odlyzko–Wolfram for E.
5. Banks–Ford–Tao and the Granville-model paper once Phase C reaches model choice.
