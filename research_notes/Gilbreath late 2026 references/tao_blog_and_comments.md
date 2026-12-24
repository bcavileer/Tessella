# Tao's 11 July 2026 Gilbreath blog post and its comment thread

Research notes, 24 December 2026. All web sources were fetched on that date. Where a claim
rests on a single automated read of a long page, that is said explicitly. Nothing here is
reconstructed from memory: the model's knowledge cutoff precedes these items.

## Q1. Does the post exist at that URL, with that title and date?

### Takeaway

Yes. Both the post and the preprint exist exactly as the brief describes, and the brief's
headline claim about the comments is substantially correct: there is one comment giving an
"exact two-separated concentration" value and an "exact cutoff-parity law", by Emmanuel
Audigé, and those are his own section headings.

### Cited Findings

- The URL resolves to a real post, not a 404. Page title as served:
  "Gilbreath's conjecture: a Cramér random model and a deterministic analysis | What's new"
  (the "| What's new" suffix is the blog's own title). Publication date **11 July 2026**;
  filed under math.CO, math.NT, math.PR —
  [Tao, What's new](https://terrytao.wordpress.com/2026/07/11/gilbreaths-conjecture-a-cramer-random-model-and-a-deterministic-analysis/)
- Opening line announces the preprint with Zachary Chase and Zach Hunter; the post notes the
  conjecture was proposed about eighty years earlier by Proth — [same](https://terrytao.wordpress.com/2026/07/11/gilbreaths-conjecture-a-cramer-random-model-and-a-deterministic-analysis/)
- arXiv:2607.08712 exists. Title identical to the post title. Authors Zachary Chase, Zach
  Hunter, Terence Tao. Primary class math.CO. 28 pages, 8 figures.
  DOI 10.48550/arXiv.2607.08712 — [arXiv abs](https://arxiv.org/abs/2607.08712)
- Submission history shows **only v1: Thu, 9 Jul 2026 17:23:57 UTC (478 KB)**, submitted by
  Zach Hunter. The page cites "arXiv:2607.08712v1 [math.CO] for this version" and lists no
  later version — [arXiv abs](https://arxiv.org/abs/2607.08712)
- Abstract (paraphrase of the fetched text; arXiv's own wording was not quotable at length):
  the analogue of Gilbreath's conjecture holds for a Cramér random model in which normalized
  prime gaps are replaced by independent geometric random variables of logarithmic size;
  preliminary analysis is given of the associated continuous probabilistic model; and a
  deterministic "inverse theorem" identifies, assuming a Cramér-type bound on prime gaps, the
  possible obstructions — long blocks of zeroes, or very long shallow blocks taking values in
  {0, d} for some d ≥ 2 — [arXiv abs](https://arxiv.org/abs/2607.08712)
- A mirror of the post exists on the Harvard TagTeam aggregator, dated 2026-07-12 —
  [TagTeam](https://tagteam.harvard.edu/hub_feeds/3899/feed_items/18542401)

### Inferences

- The repository corpus's description of the paper ("the pattern holds almost surely in the
  Cramér model, plus a deterministic criterion") is accurate against the actual abstract.

### Gaps

- arXiv's abstract could not be quoted verbatim in full by the fetch tool (length limit on
  source quotes). The paraphrase above is faithful but is not a quotation.

## Q2. What the post says beyond the paper: obstructions, difficulty, and suggested routes

### Takeaway

The post's framing contribution is the PDE/"discrete nonlinear wave equation" picture and an
explicit statement that the deterministic route reduces asymptotic Gilbreath to "several more
tractable-looking (though complicated to state) assertions" about iterated prime differences
which are nevertheless "well out of reach". The two obstructions are stated in the post with
explicit scales. Tao offers a parity heuristic as the reason the odd cases are easy and the
even-d case is the genuine difficulty; he does **not** invoke Hardy–Littlewood, sieve theory,
ergodic theory, Ducci sequences, cellular automata, 2-adics or max-plus algebra.

### Cited Findings

All from the post body — [Tao, 11 July 2026](https://terrytao.wordpress.com/2026/07/11/gilbreaths-conjecture-a-cramer-random-model-and-a-deterministic-analysis/)

- **Framing.** Tao treats the array as a discrete nonlinear "wave equation" problem: the
  primes are initial data, each row is a step in "time" pointing downward, and each entry is
  the absolute difference of the two entries above it.
- **Numerics quoted.** The conjecture has been checked for the first 3.34 × 10¹¹ rows
  (Odlyzko; π(10¹³) ≈ 3.34 × 10¹¹).
- **Baseline heuristic.** Apart from the leading term, every entry in each row is even, and
  the maximum entry should shrink as rows progress, so the first entry should reach 1 or 0 by
  parity.
- **Obstruction 1 — long zero strings.** A run of consecutive zeroes longer than **log¹⁰ N**.
  Iterations then fail to shrink the non-zero entries bordering the run. Tao argues this is
  heuristically rare because parity can be computed explicitly via the identity
  **|a − b| ≡ a + b (mod 2)**, so constant-parity runs of that length should almost surely not
  exist.
- **Obstruction 2 — long shallow {0, d} blocks.** After some number *i* of iterations, a block
  of length about **exp(log^{1/10} N) · i** that is entirely {0, d}-valued for some **d ≥ 2**.
  Such a block persists for roughly its own length, delaying the drop of the maximum below *d*.
  **For odd d, parity shows this is extremely unlikely. For even d, the heuristic needs strong
  joint-independence assumptions**, as in the paper's probabilistic analysis.
- **Tao says these two are essentially the only failure modes**, via an elementary "inverse
  theorem" coming from a more careful analysis of the "towers of triangles" in the argument.
- **Difficulty, in Tao's words.** The deterministic route reduces the asymptotic Gilbreath
  conjecture to "several more tractable-looking (though complicated to state) assertions" about
  iterated prime differences, but proving them "seems well out of reach at the moment". The
  heuristic arguments cannot be made rigorous with current technology, and "even the first step
  of proving Cramér's conjecture is far out of reach".
- **Models.** Cramér model: normalized prime gaps roughly geometric with mean about (log n)/2.
  Chase's earlier theorem covers initial entries uniform on {0,…,f(n)−1} with
  2 ≤ f(n) ≤ (1/10)·(log log n)/(log log log n); the new paper extends to f(n) = o(n) and to
  non-uniform distributions **not concentrated on any 2-separated set**, the key hypothesis
  being that the distribution avoids concentration on sets such as the evens, the odds, or the
  multiples of 3.
- **Continuous model.** Exponential initial data with mean 1; row means satisfy
  **c₀ = 1, c₁ = 1, c₂ = 7/9, c₃ = 227/288**. Tao proves **c₀ + … + c_n ≥ log(n + e)** but says
  the true decay rate is unknown; a 1/k decay is weakly supported numerically and would be
  consistent with the conjecture.
- **Mechanism.** Each "tower" occurs with exponentially small probability and there are
  subexponentially many towers, so a union bound plus Borel–Cantelli applies; a **2-separated
  preimage property of the map a ↦ |a − c|** drives the estimate.
- **A side route that was abandoned.** An earlier version of the argument needed to pack large
  upward triangles with smaller downward ones; this produced a MathOverflow question answered
  by Fedja Nazarov and Anders Martinsson. Tao later optimized the argument so the answer was no
  longer needed.

### Inferences

- The post's parity identity |a − b| ≡ a + b (mod 2) is exactly the fact the repository corpus
  formalizes as `halfGap_parity` in note 24: the parity shadow of the half-gap triangle is the
  XOR (Ducci-mod-2 / Pascal-mod-2) triangle. Tao uses it only as a heuristic device for ruling
  out long constant-parity runs; the corpus pushes the same identity further, to a Lucas-type
  popcount grading. **The grading is not in the post.** (Inference from comparing the post text
  with /workspaces/Tessella/docs/research/gilbreath/24-mod-four-census.md, lines 9–25.)
- Tao's "even d" caveat identifies precisely where the corpus's mod-4 work bites: the odd-d
  obstruction dies by parity mod 2, so the residual difficulty is a mod-4 (or higher 2-adic)
  question — which is what the corpus's mod-4 census measures. Tao does not make this
  connection explicitly.

### Gaps

- The post body could not be transcribed verbatim (the fetch tool declined to reproduce most
  of it). Quoted fragments above are short and are marked as quotes; the rest is close
  paraphrase from a single automated read.
- The post does **not** list the "several more tractable-looking assertions" explicitly, so the
  brief's phrasing ("which exact deterministic assertions about prime gaps would transfer the
  random-model result") has no itemized answer in the post. Only the two obstruction shapes are
  given.

## Q3. The comment thread: every substantive comment, with commenter, date and content

### Takeaway

The thread holds **15 comments**, no pagination. Tao replied exactly **twice**, both on
13 July 2026, and to neither of the two mathematically substantive late comments. The brief's
"quantitative follow-ups on exact two-separated concentration and cutoff-parity laws" is **one**
comment, by Emmanuel Audigé (24 July 2026), and it directly matches — and sharpens to an
equality with uniqueness — the corpus's escape bound 1/(2 − p). It is **unrefereed, unreplied-to
and self-presented**: Audigé labels nothing a theorem or proposition and never writes "proved".

### Cited Findings — thread structure

- Heading shows **15 comments**; no "Older Comments"/"Newer Comments" links; the 15 visible
  comments match the stated count, so the thread appears complete —
  [post](https://terrytao.wordpress.com/2026/07/11/gilbreaths-conjecture-a-cramer-random-model-and-a-deterministic-analysis/)
- Bylines in page order (name, timestamp as printed):
  1. Anonymous — 13 July 2026, 7:31 am
  2. **Terence Tao** — 13 July 2026, 9:11 am
  3. Anonymous — 13 July 2026, 9:56 am
  4. **Terence Tao** — 13 July 2026, 10:53 am
  5. Michael M. Ross — 29 July 2026, 6:27 pm
  6. Michael M. Ross — 13 July 2026, 12:10 pm
  7. Pingback, "Visualizing the Gilbreath expectation sequence | What's new" — 14 July 2026, 9:16 am
  8. **Emmanuel Audigé** — 24 July 2026, 6:21 am
  9. Wen Huang — 29 July 2026, 1:07 pm
  10. Sebastian Welk — 5 December 2026, 11:53 pm
  11. Vic (VIC·TORI) — 13 December 2026, 12:22 pm
  12. usually8f099601bc (signed Viktor) — 14 December 2026, 8:54 am
  13. Sebastian Welk — 15 December 2026, 9:58 am
  14. Malcolm Christopher — 15 December 2026, 1:37 am
  15. Sebastian Welk — 17 December 2026, 3:44 am
  — [post comment thread](https://terrytao.wordpress.com/2026/07/11/gilbreaths-conjecture-a-cramer-random-model-and-a-deterministic-analysis/)
- WordPress orders replies under their parents, so #5 (29 July) appears before #6 (13 July);
  that is nesting, not a date error.

### Cited Findings — comment 8, Emmanuel Audigé, 24 July 2026, 6:21 am (the main one)

Subject line: **"An exact cutoff-parity law and quantitative bound for the Cramér–Gilbreath
model"**. Opening: "Dear Professor Tao," — after working through the paper he found that
"the two-separated concentration parameter appearing in **Proposition 4.1** can be evaluated
exactly for the geometric model". Section headings, verbatim: "Exact two-separated
concentration in the geometric model"; "1. Exact extremizer"; "2. Exact stability identity";
"3. Exact cutoff-parity law"; "4. Exact coefficient in the Cramér model"; "5. Explicit
finite-n Cramér–Gilbreath bound". All from
[the post's comment thread](https://terrytao.wordpress.com/2026/07/11/gilbreaths-conjecture-a-cramer-random-model-and-a-deterministic-analysis/).

Setting: X geometric, P(X = k) = p·qᵏ for k ≥ 0, q = 1 − p, 0 < p < 1. A 2-separated set is a
set of nonnegative integers whose distinct elements differ by at least 2. Λ₂(X) := sup over
2-separated A of P(X ∈ A).

1. **Exact extremizer (boxed as exact).**
   Λ₂(X) = Σ_{m ≥ 0} p·q^{2m} = 1/(1 + q) = **1/(2 − p)**, with the even nonnegative integers
   A = 2ℤ_{≥0} "the unique maximizing set". Argument given: a 2-separated set contains at most
   one element of each pair {2m, 2m+1}, and p·q^{2m} > p·q^{2m+1}; summing the larger term of
   each pair gives the bound, with equality only for the even set.

2. **Exact stability identity** (introduced with "Indeed"):
   1/(2 − p) − P(X ∈ A) = Σ_{m ≥ 0} p·q^{2m}·( 1_{A ∩ {2m, 2m+1} = ∅} + p·1_{2m+1 ∈ A} ),
   with the per-pair deficit table: 0 if 2m ∈ A; p²q^{2m} if 2m+1 ∈ A; pq^{2m} if the pair
   misses A.

3. **Exact cutoff-parity law.** Define X_D = X if X ≤ D, and X_D = ε if X > D, with ε
   independent, P(ε = 0) = P(ε = 1) = 1/2. Then
   Λ₂(X_D) = Σ_{0 ≤ k ≤ D, k even} p·q^k + q^{D+1}/2
   = **(1/(2 − p))·( 1 + ((−1)^D / 2)·p·q^{D+1} )**, so
   Λ₂(X_D) − Λ₂(X) = ((−1)^D / (2(2 − p)))·p·q^{D+1}.
   Hence D even ⇒ Λ₂(X_D) > Λ₂(X); D odd ⇒ Λ₂(X_D) < Λ₂(X). The maximizing pattern on the
   support of X_D is said to be "uniquely the even pattern".

4. **Exact coefficient in the Cramér model.** With p_j = 2/(2 + log j), q_j = log j/(2 + log j):
   ρ_j := Λ₂(X_j) = (log j + 2)/(2(log j + 1)) = 1/2 + 1/(2(log j + 1)) for j ≥ 2, ρ₁ = 1. Then
   Π_{j=1}^{n} ρ_j = 2^{−(n−1)}·exp( n/log n − n/(2 log² n) + O(n/log³ n) ),
   and its square root is 2^{−(n−1)/2}·exp( n/(2 log n) − n/(4 log² n) + O(n/log³ n) ).
   Supporting steps shown: 2ρ_j = 1 + 1/(1 + log j);
   log(2ρ_j) = 1/log j − 3/(2 log² j) + O(1/log³ j); and the sums
   Σ_{j ≤ n} 1/log j = n/log n + n/log² n + O(n/log³ n),
   Σ_{j ≤ n} 1/log² j = n/log² n + O(n/log³ n), stated without proof.

5. **Explicit finite-n bound.** With F_n = { a^{(n−1,1)} > 1 } and
   ρ_{j,D} = (1/(2 − p_j))·(1 + ((−1)^D/2)·p_j q_j^{D+1}),
   P(F_n) ≤ Σ_{j=1}^{n} q_j^{D+1} + 2^D·(en/D + e)^{2D}·( Π_{j=1}^{n} ρ_{j,D} )^{1/2}
   ≤ n·q_n^{D+1} + 2^D·(en/D + e)^{2D}·[ Π_{j=1}^{n} (1/(2 − p_j))(1 + ((−1)^D/2) p_j q_j^{D+1}) ]^{1/2}.
   Taking D = ⌊δn⌋, 0 < δ < 1: n·q_n^{D+1} ≤ n·exp(−(2δ + o(1))·n/log n), and
   P(F_n) ≤ n·exp(−(2δ + o(1))·n/log n) + exp((Φ(δ) + o(1))·n) with
   **Φ(δ) = δ·log 2 + 2δ·log( e(1+δ)/δ ) − (log 2)/2**,
   unique positive zero **δ\* = 0.0370366917265559…**, and **Φ(0.03) = −0.0536121728894…**.
   For 0 < δ < δ\*, with c_δ = −Φ(δ) > 0:
   P( a^{(n−1,1)} > 1 ) ≤ n·exp(−(2δ + o(1))·n/log n) + exp(−(c_δ + o(1))·n);
   at δ = 0.03 the second term is exp(−(0.0536121728… + o(1))·n).
   The inequalities are said to follow from the paper's **Proposition 4.1**.

Status, as read off the comment itself: Sections 1–3 and the ρ_j and ρ_{j,D} closed forms are
presented as **exact**, with short derivations ("Indeed"). The product asymptotics in §4 and the
final bound in §5 are **asymptotic with o(1)/O(·) terms** and lean on stated-but-unproved sum
asymptotics and on the paper's Proposition 4.1, which the comment does not restate. Audigé
**does not call anything a theorem or a proposition and never writes "proved"**; he characterizes
the work as turning "the qualitative two-separated estimate … into an exact concentration law"
and the §3 result as "a quantitative strengthening" of the almost-sure Cramér–Gilbreath
conclusion. **No reply from Tao and no reply from any other commenter.**

### Cited Findings — other comments

- **#1 Anonymous / #2 Tao (13 July, 9:11 am).** Anonymous asks why probability can model
  primes at all (n is either prime or not, so why not 1/2?). **Tao replies** that the primes are
  deterministic but conjectured pseudorandom in several senses, and points to his 2015
  supplement on probabilistic models and heuristics for the primes.
- **#3 Anonymous (13 July, 9:56 am) / #4 Tao (13 July, 10:53 am).** Anonymous reports extending
  the explicit constants c_i of Section 1.3 by **c₄, c₅, c₆**, via a sign-cone decomposition of
  the simplex representation in exact rational arithmetic, with a GitHub repository. **Tao
  replies** that he will note the extended values in the next manuscript revision, that a Monte
  Carlo check shows an excellent fit, that the OEIS contains neither the numerators nor the
  denominators, and suggests submitting them (assuming lowest terms).
- **#6 Michael M. Ross (13 July, 12:10 pm)** confirms gcd = 1 (lowest terms) and says an OEIS
  submission is underway. **#5 Ross (29 July, 6:27 pm)** reports OEIS **A397880** and **A395556**
  published that day.
- **#7 Pingback (14 July, 9:16 am)**: "Visualizing the Gilbreath expectation sequence | What's
  new", reproducing Figure 1 from a Chase–Hunter paper.
- **#9 Wen Huang (29 July, 1:07 pm).** Heuristic analogy with the **strong Goldbach conjecture**:
  finite {0, d} two-valued obstacle segments permit pairings while infinite ones break coverage;
  suggests the constant **L in Theorem 1.6** quantifies a finite tolerance; asks whether **sieve
  error terms** are being overlooked. Heuristic/interrogative, not a claim. **No Tao reply.**
- **#10 Sebastian Welk (5 December, 11:53 pm).** Monte Carlo: reproduces c₂ = 7/9, c₃ = 227/288,
  with fits that split by row parity; compares the model's gap behaviour with prime gaps, which
  show a ratio band of about **0.73 to 1.00**; reports that adding uniform noise to prime gaps
  destroys the taming behaviour while rounding restores it. Explicitly experimental.
- **#11 Vic (VIC·TORI) (13 December, 12:22 pm).** Introduces a "human–AI" project and a paper on
  "diagonal compensation", exact thresholds and finite certification, and asks Tao for an
  assessment. No reply.
- **#12 usually8f099601bc / Viktor (14 December, 8:54 am).** Statistics over 109 nested
  normalized prime-gap sequences: ratio **B/H from 1.294 to 2.000 (mean 1.629)**, **S/B from
  1.000 to 1.265 (mean 1.124)**; mentions exact conditions for "diagonal compensation" and a
  "resource-transfer inequality"; offers data exchange.
- **#13 Sebastian Welk (15 December, 9:58 am).** Assesses the VIC·TORI paper (v1.1.0): verifies a
  coverage condition C(r) against a theorem of Muney with **zero violations on prime diagonals up
  to about 10⁷**; cites transition counts such as **π(10⁹) − 2 = 50,847,532**; notes the minimum
  margin is **exactly zero on about 50% of prime diagonals**; extends the observations to
  lucky-number triangles. States he is not a mathematician and that AI assisted.
- **#14 Malcolm Christopher (15 December, 1:37 am).** Preprint on **exact stopping criteria for
  Gilbreath arrays**, built on **Lemma 3.8 of Chase–Hunter–Tao**. Claims (a) a stopping criterion
  for rows starting with 1 whose entries lie in **{0, 2, 4}**; (b) a maximum-mask formula; (c) an
  extinction-depth formula computed with a **binary subset transform in O(n log(n+1)) bit
  updates**. Asks whether these are already known; notes they are elementary and do not resolve
  the conjecture. **No Tao reply.**
- **#15 Sebastian Welk (17 December, 3:44 am).** Independent brute-force check of Christopher's
  Table 1: all 16 values agree; the {0,2} stop column matches **OEIS A402424** under a different
  counting convention; Christopher's Theorem 2 matches Welk's own structure theorem; links a
  Zenodo note on the triangle family.

All of the above from
[the comment thread](https://terrytao.wordpress.com/2026/07/11/gilbreaths-conjecture-a-cramer-random-model-and-a-deterministic-analysis/).

### Inferences

- **Audigé's §1 is exactly the corpus's escape bound, promoted to an equality with
  uniqueness.** The corpus proves in Lean `sum_geomPmf_le_of_separated : 0 < p → p ≤ 1 →
  Separated S → ∑ k ∈ S, geomPmf p k ≤ 1/(2 − p)` and its `tsum` form, by the same pairing
  argument — "the [weight] of k+1 is (1 − p) times that of k, so the paired sum is exactly
  (2 − p) times the sum over S"
  (/workspaces/Tessella/docs/research/gilbreath/23-probability-layer.md, lines 42–53).
  Audigé adds (i) attainment, by A = 2ℤ_{≥0}, hence sharpness, and (ii) uniqueness of the
  maximizer, and (iii) the exact deficit identity for non-extremal A. The corpus's companion
  facts `escape_le_half_mul` (1/(2 − p) ≤ (1 + p)/2, so the bound → 1/2 as p → 0) are consistent
  with Audigé's ρ_j = 1/2 + 1/(2(log j + 1)).
  **So the corpus's bound is not superseded; it is the inequality half of Audigé's §1, and the
  corpus has it machine-checked where Audigé's is an unrefereed blog comment.** Audigé's §2 and
  §3 are genuinely new relative to the corpus as read.
- **The "cutoff-parity law" is about truncating the geometric variable, not about the array's
  rows.** It is unrelated to the corpus's mod-4 parity work in note 24 — different objects. The
  brief's pairing of "two-separated concentration and cutoff-parity" is accurate as a description
  of Audigé's comment, but a reader should not expect it to touch note 24's identity
  zrun(r+1) = max(zrun(r), orun(r)) − 1 or the two-point law delta(r) ≈ c(r)/(r log X).
- **Nothing in the thread matches, mentions or sharpens note 24's results.** I found no comment
  discussing zero-run/one-run identities, the mod-4 residue triangle, or two-point prime
  correlations at separation r. The nearest neighbours are Christopher's extinction-depth /
  binary-subset-transform construction (a Lucas/XOR-flavoured object, over {0,2,4} rather than
  mod 4) and Welk's "{0,2} parity dynamics" remark. The corpus's note-24 results appear to be
  unduplicated in this thread.
- Audigé's §5 is a *finite-n* quantitative version of Theorem 1.2-type conclusions; the corpus
  does not, as far as these notes' targeted reads show, contain any finite-n failure-probability
  bound of this shape. If it is correct it is strictly more informative than an almost-sure
  statement, which is why it is worth checking: Φ(δ) and δ\* ≈ 0.0370 are cheap to verify
  numerically.

### Gaps

- **Whether Audigé's claims are correct** was not checked here beyond reading them. One
  independent arithmetic spot-check appeared in the fetch itself: Φ(0.03) ≈ −0.0537, matching his
  stated −0.05361…. Sections 1–3 are short enough to verify by hand or in Lean; §4–5 are not
  verified.
- **Audigé's "Proposition 4.1"** of the paper, on which §5 rests, was not retrieved, so the
  validity of his substitution of ρ_{j,D} into it is unchecked.
- A single read reported Audigé's comment id as **#693708** and mis-paired his timestamp with
  Wen Huang's; a second, byline-only read settled the ordering as given above (Audigé 24 July
  6:21 am, Huang 29 July 1:07 pm). Treat the comment id as unverified.
- None of the late-2026 commenters (Vic/VIC·TORI, Viktor, Welk, Christopher) are identifiable as
  mathematicians; two state outright that they are not, and that AI assisted. Their numbers may
  still be checkable, but none has a Tao reply or any refereeing.

## Q4. New proof strategies, invariants, potential functions, dualities, cross-field links

### Takeaway

Thin. The thread contains **no** proposal of a global invariant, potential function, duality,
or link to Ducci sequences, cellular automata, 2-adic structure, or tropical/max-plus algebra.
The only strategy-flavoured suggestions are Wen Huang's Goldbach-pairing analogy (heuristic,
unanswered) and Malcolm Christopher's elementary stopping-criterion machinery.

### Cited Findings

- The post body does not mention Hardy–Littlewood, sieve methods, ergodic theory, the parity
  problem as a named topic, Ducci sequences, cellular automata, 2-adic methods, or max-plus
  algebra — [post](https://terrytao.wordpress.com/2026/07/11/gilbreaths-conjecture-a-cramer-random-model-and-a-deterministic-analysis/)
  (negative result from an automated read of the first 100,000 characters).
- The comment thread contains 2-separated sets, concentration bounds and a truncation parity
  effect (Audigé); binary subset transforms and a "{0,2} parity dynamics" remark (Welk,
  Christopher); and **no** explicit discussion of Ducci sequences, cellular automata or max-plus
  structure — [comment thread](https://terrytao.wordpress.com/2026/07/11/gilbreaths-conjecture-a-cramer-random-model-and-a-deterministic-analysis/)
- Wen Huang (29 July 2026) is the only commenter proposing a cross-problem analogy: strong
  Goldbach, via pairings on finite {0, d} obstacle segments, with a question about sieve error
  terms — [comment thread](https://terrytao.wordpress.com/2026/07/11/gilbreaths-conjecture-a-cramer-random-model-and-a-deterministic-analysis/)
- An unrelated self-published write-up claims a "Gilbreath–Collatz structural isomorphism" and a
  Lean 4 file `GilbreathConjecture.lean` with 10 theorems under Mathlib v4.27.0, numerically
  checked only to k ≤ 500, authored with AI assistance — [dev.to post](https://dev.to/fc0web/five-unsolved-problem-deep-dives-and-the-gilbreath-collatz-structural-isomorphism-rei-aios-paper-31jh).
  **Low-credibility, unverified; flagged only so it is not mistaken for a real result.**
- An arXiv preprint "Piercing Gilbreath's Conjecture: From Deep Number Theory Insights to Fintech
  and Cybersecurity", arXiv:2607.04166, posted 5 July 2026, attributed in search results to
  Vincent Granville, proposes a different approach; no Lean component —
  [arXiv](https://arxiv.org/abs/2607.04166). Title and framing suggest it is not a serious
  contribution to the conjecture; not assessed here.

### Inferences

- The absence of cellular-automaton / Ducci framing in Tao's post is notable given that the
  corpus has a whole phase on it (`07-phase-e-cellular-automata.md`). The connection is apparently
  not part of the CHT line of attack, which is probabilistic plus a combinatorial inverse theorem.

### Gaps

- No MathOverflow thread on the new paper was located (only the older, now-superseded packing
  question answered by Nazarov and Martinsson, which the post mentions). No Lean Zulip thread on
  Gilbreath was found; one search returned nothing on point, so this is weak evidence of absence,
  not proof.
- I did not search Mastodon or other social channels.

## Q5. arXiv revisions, and the Theorem 1.2 versus 1.3 numbering

### Takeaway

**No revision: only v1 exists** as of 24 December 2026, despite Tao's 13 July promise to record
the extended constants "in the next manuscript revision". So theorem numbering and constants are
unchanged since July. The corpus's 1.2-versus-1.3 ambiguity is now settled from the paper itself:
**Theorem 1.2 is the Cramér geometric model**, Theorem 1.3 is the general random model, and 1.2
is deduced from 1.3.

### Cited Findings

From the paper's HTML, section 1 — [arXiv:2607.08712v1 HTML](https://arxiv.org/html/2607.08712v1)

- **Theorem 1.1 (uniform random model).** f : ℕ → ℕ with 2 ≤ f(n) ≤ (1/10)·(log log n)/(log log log n)
  for large n; a_n independent uniform on {0,…,f(n)−1}. Then almost surely the left diagonal is in
  {0,1} after finitely many rows.
- **Theorem 1.2 (Cramér random model).** a_n independent geometric with parameter 2/(2 + log n), so
  **P(a_n = k) = (1 − 2/(2 + log n))^k · 2/(2 + log n)**. Then almost surely the left diagonal is in
  {0,1} after finitely many rows.
- **Theorem 1.3 (general random models).** For every ε > 0 there is δ > 0 such that, for
  independent non-negative-integer a_n satisfying (i) almost surely a_n ≤ δn for all but finitely
  many n, and (ii) for all but finitely many n, **P(a_n ∈ A) ≤ 1 − ε for every 2-separated set
  A ⊂ ℤ**, the left diagonal is almost surely in {0,1} after finitely many rows. **The paper states
  that Theorem 1.2 follows from Theorem 1.3.**
- **Theorem 1.6 (deterministic criterion).** Parameters M, L ≥ 1, integers 1 ≤ N′ ≤ N, and
  1 < R₀ < … < R_M < (N − N′)/2 with **R_m ≥ 4R_{m−1}** for m = 1,…,M, and **R₀ ≥ 100·L·8^M**.
  Hypotheses: (i) a_n ≤ 2^M; (ii) no run of L consecutive zeros in the array; (iii) no long shallow
  {0,d}-valued block with **2^{M−m} < d ≤ 2^{M−m+1}**, length ≥ **R_m − 3R_{m−1}**, and depth
  ≤ **2R_{m−1}**. Conclusion: **a_{(N−1,1)} ∈ {0,1}**. The text mentions "a sufficiently large
  absolute constant C₁" but no C₁ appears in the displayed condition. Example parameters given in
  the paper: **L = ⌊log¹⁰ N⌋**, **10 log log N ≤ M ≤ log^{1/10} N**, **R_m = 100·L·8^{(m+1)M}**.
  The paper does **not** literally write exp(log^{1/10} N); it gives M ≤ log^{1/10} N, and the
  depth bound in the heuristic hypotheses is **i ≪ exp(O(M²))**.
- **Lemma 3.8 (Parentage).** For ℤ_{≥0}-valued initial data and d ≥ 1, if I is a {0,d}-valued block
  of depth at least 1 attaining d at least once, then at least one of: (i) I⁻ is {0,d}-valued and
  attains both 0 and d; (ii) I⁻ is {a, a+d}-valued for some integer 0 < a < d and attains both a and
  a+d; (iii) I⁻ attains some integer value ≥ 2d.
- Submission history lists only v1 (9 July 2026); PDF metadata date 2026-07-10T01:12:50; the page
  cites v1 as "this version" — [arXiv abs](https://arxiv.org/abs/2607.08712)
- A copy of the paper is also hosted at
  [people.maths.ox.ac.uk/chase/gilbreath.pdf](https://people.maths.ox.ac.uk/chase/gilbreath.pdf)
  (Chase's own page); whether it differs from arXiv v1 was not checked.

### Inferences

- The corpus's `deterministic_criterion` with C₁ = 6 (note 20) and guido-91's C₁ = 17 are both
  sharpenings of the paper's unspecified "sufficiently large absolute constant C₁"; the paper's own
  displayed requirement is R₀ ≥ 100·L·8^M, matching the corpus's record of "constant 100, here 6"
  (/workspaces/Tessella/docs/research/gilbreath/20-deterministic-criterion.md, line 363).
  The corpus's `deterministic_criterion_uniform`, which drops R_m ≥ 4R_{m−1} for evenly spaced
  scales, has no counterpart in the paper as read.
- The corpus README's line "Arzeno also covers Theorems 1.2 and 1.3" and note 20's
  "Arzeno's probability layer (CHT Theorem 1.2)" are therefore consistent with the paper: 1.2 is
  the Cramér geometric statement, and the 2-separated concentration hypothesis lives in 1.3(ii).
  **Audigé's Λ₂ computation is precisely the evaluation of the ε in Theorem 1.3(ii) for the
  geometric laws of Theorem 1.2** — he gives ε = 1 − 1/(2 − p) exactly, where the paper only needs
  some ε > 0.

### Gaps

- The arXiv PDF could not be parsed directly by the fetch tool (binary FlateDecode); the theorem
  statements above come from arXiv's HTML rendering of v1, read once. They are close paraphrases
  with the formulas preserved, not transcriptions.
- The Oxford-hosted PDF was not compared against arXiv v1, so a silently updated author copy
  carrying the extended constants c₄–c₆ cannot be ruled out.
- The HTML read covered the first 100,000 of 109,839 characters; the last ~10,000 were not read,
  so a late appendix or a numbering remark there is unseen.

## Q6. Follow-up papers and posts after July 2026

### Takeaway

I found **no follow-up paper** by Chase, Hunter or Tao, and **no second Tao blog post** that I
could verify as his. The post's own 14 July pingback, "Visualizing the Gilbreath expectation
sequence", is a real follow-up item but I could not confirm who hosts it. The visible activity
since July is third-party: an OEIS submission, a Zenodo note on the decay constants, and the
December blog commenters.

### Cited Findings

- **No arXiv revision and no new Chase/Hunter/Tao Gilbreath paper** surfaced in search; searches
  returned only the original preprint, Chase's 2020 precursor "A random analogue of Gilbreath's
  conjecture" (arXiv:2005.00530, published Math. Annalen 2024), and third-party items —
  [arXiv 2005.00530](https://arxiv.org/abs/2005.00530); [search results](https://arxiv.org/abs/2607.08712)
- **"Progress on Gilbreath's conjecture" is John D. Cook's post, not Tao's**, dated 11 July 2026 —
  [johndcook.com](https://www.johndcook.com/blog/2026/07/11/progress-on-gilbreaths-conjecture/).
  It is also mirrored at [TagTeam hub 1978](https://tagteam.harvard.edu/hub_feeds/1978/feed_items/18542333).
  It says the authors do not claim a proof, quotes a line to the effect that "we cannot
  (personally) resolve Gilbreath's conjecture", and repeats Tao's point that making the heuristics
  rigorous seems beyond current technology since Cramér's conjecture is itself far out of reach.
- **"Visualizing the Gilbreath expectation sequence"** (pingback on Tao's post, 14 July 2026,
  9:16 am) builds the Gilbreath array from n+1 i.i.d. exponential(1) variables, defines c_n as the
  expected left-diagonal entry, says the asymptotics remain mysterious and the sequence is not
  monotonic — "in fact the authors cannot even prove it is bounded" — and reports a Monte Carlo of
  10⁶ arrays agreeing well with the theoretical values. Mirrored at
  [TagTeam hub 3899](https://tagteam.harvard.edu/hub_feeds/3899/feed_items/18547934), the same hub
  that mirrors Tao's post.
- **OEIS A397880 and A395556** were published on 29 July 2026, carrying the numerators and
  denominators of the c_i, per Michael M. Ross's comment —
  [comment thread](https://terrytao.wordpress.com/2026/07/11/gilbreaths-conjecture-a-cramer-random-model-and-a-deterministic-analysis/)
- **Zenodo, "Empirical Structure of the Gilbreath Decay Constants"**: a Monte Carlo study to depth
  8192. Reports that Chase–Hunter–Tao proved Σ c_i ≥ log(n + e), computed c₀ through c₃ exactly,
  and could not prove (c_i) bounded. Its empirical finding is **c_i ≈ C·λ^{s₂(i)}/i**, where s₂(i)
  is the binary digit sum, pointing to a conjectural 1/i decay visible only after conditioning on
  digit-sum classes — [Zenodo record 21326026](https://zenodo.org/records/21326026)
- **OEIS A402424** is referenced by Sebastian Welk (17 December 2026) as matching Malcolm
  Christopher's {0,2} stop column under a different counting convention —
  [comment thread](https://terrytao.wordpress.com/2026/07/11/gilbreaths-conjecture-a-cramer-random-model-and-a-deterministic-analysis/)

### Inferences

- The Zenodo note's digit-sum model c_i ≈ C·λ^{s₂(i)}/i is the same digit-sum ansatz the corpus
  tests and rejects: the corpus's 30,000-batch Monte Carlo to depth 16,384 finds i·c_i along powers
  of two rising faster than a + b·log i (4.66 at i = 16,384), and i = 3·2ᵏ matching i = 2ᵏ,
  "against Ross's digit-sum model" (README lines 108–110). So the corpus already contains evidence
  against the Zenodo note's central empirical claim, at four times the depth. **The Zenodo note's
  author is probably Michael M. Ross or Sebastian Welk**, but that is unconfirmed.
- The pingback's title carries the "| What's new" suffix, which is Tao's own blog title, and it is
  mirrored on the same TagTeam hub as Tao's post, so it is **plausibly a second Tao post of
  14 July 2026** about the continuous model's expectation sequence. I did not confirm its URL or
  authorship, and the summary's third-person phrasing ("the authors cannot even prove") cuts
  against Tao's authorship. **Do not report it as a Tao post without checking.**

### Gaps

- The host and author of "Visualizing the Gilbreath expectation sequence" are unresolved; one more
  fetch of the TagTeam mirror would settle it.
- No search was run for conference talks, seminar recordings, or Mastodon threads by the three
  authors after July 2026.
- Whether c₄–c₆ (or the corpus's c₇, c₈) have reached a published revision of the paper is
  unknown; arXiv still shows v1 only, so as of 24 December 2026 Tao's stated intention to record
  them has not been carried out on arXiv.
