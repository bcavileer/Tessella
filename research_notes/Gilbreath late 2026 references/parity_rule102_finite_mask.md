# Parity / Rule 102 structure of Gilbreath's conjecture: two late-2026 sources

Research pass, 24 December 2026. Both source URLs were reached. One is a near-empty
announcement post backed by a Wolfram Cloud notebook; the other is a two-page AI-generated,
unreviewed Zenodo note whose LaTeX source I read in full. Neither contradicts the corpus.
Exactly one statement in the two sources — the column-wise limsup transfer — is not in the
corpus, and it is the only part of either source worth adding.

## Q1. Do the URLs exist, and does the content match the description?

### Takeaway

Both exist. The Wolfram post's title and date match the description but it has **no body text**
(a link to a Wolfram Cloud notebook plus the GitHub repo URL) and **no replies**; the substance
is in the notebook. The Zenodo record matches its description closely, but its filename prefix
`ext_wikipedia_` and its own Provenance section mark it as AI-produced with no human peer review.

### Cited Findings

- Wolfram Community post exact title: "Rule 102 applied to Gilbreath's Conjecture - Proof for all primes below 4x10^18 - Lean verified"; author **Steph Prime** (username `Prime`); posted **December 12, 2026, 5:37pm**; category "Ideas"; tags `ruliology`, `discrete-mathematics`, `numerical-computation` — [Wolfram Community 28870](https://community.wolfram.com/t/rule-102-applied-to-gilbreaths-conjecture-proof-for-all-primes-below-4x10-18-lean-verified/28870)
- The post body consists only of: an "Open in Wolfram Cloud" link (`https://www.wolframcloud.com/obj/c476eb85-57e1-4a78-8f1d-db2fc31aec79`), the repo URL `https://github.com/sudodotslashsteph/gilbreaths-wall-finite-proof-lean`, and the repo's one-line description "A Lean verified proof validating Gilbreath's conjecture for all primes below 4 x 10^18". No theorem statements, no Lean code, no paper links on the post page itself — [Wolfram Community 28870](https://community.wolfram.com/t/rule-102-applied-to-gilbreaths-conjecture-proof-for-all-primes-below-4x10-18-lean-verified/28870)
- **No replies or comments are shown on the post page.** The only other items on the page are unrelated "related topics" links — [Wolfram Community 28870](https://community.wolfram.com/t/rule-102-applied-to-gilbreaths-conjecture-proof-for-all-primes-below-4x10-18-lean-verified/28870)
- Zenodo record exact title: "The Gilbreath Conjecture (Wikipedia/Gilbreath.lean): Finite-Mask Recurrence and Conditional Bound Transfer"; author **Yi Yu** (affiliation given as New York University); dated **30 November 2026**; DOI **10.5281/zenodo.24700471**; resource type **Preprint**; version v1; licence CC BY 4.0; no keywords; no related identifiers; no communities — [Zenodo 24700471](https://zenodo.org/records/24700471)
- Record files: `ext_wikipedia_gilbreath_gilbreath_conjecture_sc.pdf` (75.6 kB) and `...sc.tex` (8.0 kB), 83.6 kB total — [Zenodo 24700471](https://zenodo.org/records/24700471)
- The note's own abstract carries the line: "Status: written proof, AI-reviewed, not formalized in Lean; no human peer review." — [paper .tex source](https://zenodo.org/records/24700471/files/ext_wikipedia_gilbreath_gilbreath_conjecture_sc.tex)
- Provenance section, verbatim in substance: "The result and proof were produced by AI models (Claude Opus 5.5, gpt-6.2-sol, and gpt-6.2-astra) in an automated pipeline. They were checked by Claude Sonnet, gpt-6.2-sol at high and xhigh effort, and an independent Claude Opus review that included a literature search. There was no human peer review. The author takes responsibility for the note." — [paper .tex source](https://zenodo.org/records/24700471/files/ext_wikipedia_gilbreath_gilbreath_conjecture_sc.tex)
- A general web search for the Wolfram post's title and for "Yi Yu finite-mask recurrence Gilbreath" returned **no** companion material, critique, mirror or citation of either source — [search 1](https://community.wolfram.com/t/rule-102-applied-to-gilbreaths-conjecture-proof-for-all-primes-below-4x10-18-lean-verified/28870); [search 2](https://zenodo.org/records/24700471)

### Inferences

- The `ext_wikipedia_` filename prefix and the "(Wikipedia/Gilbreath.lean)" parenthetical in the
  title are unexplained on the record page. Read together with the Provenance section, they most
  likely name a slot in an automated pipeline that takes Wikipedia mathematics articles as seeds
  and emits a LaTeX note plus a (here absent) Lean target file. This is an inference, not stated.
- The Zenodo note is a **two-page note with one theorem (two parts) and one proof**, not a paper.
  It cites four items and no late-2026 work at all.

### Gaps

- I could not extract text from the PDF (subsetted CID fonts; a crude stream decompression
  recovered 11.7 kB of glyph strings with no readable keywords). I therefore read the `.tex`
  source instead. The Zenodo record page's own abstract summary matches the `.tex` abstract
  point for point, so I am confident the `.tex` is the paper, but I have not byte-verified that
  the PDF and the `.tex` agree.
- Whether the Wolfram post ever had replies that were removed, and whether a separate Lean Zulip
  thread exists, I could not determine (see Q2, corpus correction).

## Q2. Wolfram post: same work as the repo in note 12, or does it add anything?

### Takeaway

It is **the same work** — the same repository, the same certificate, the same Lean theorem. The
post adds a Wolfram Language exposition (the notebook) and two small facts note 12 does not
record, but **nothing mathematically new**, no further ranges, no critique, no discussion. Note 12
remains strictly more precise about the Lean/trusted boundary; the post's title "Lean verified"
overstates what the Lean kernel checks.

### Cited Findings

- The notebook states the headline as: "Every row of Gilbreath's prime triangle through π(4 × 10¹⁸) − 1 starts with 1", with π(4 × 10¹⁸) − 1 = **95,676,260,903,887,606** — [Wolfram Cloud notebook](https://www.wolframcloud.com/obj/c476eb85-57e1-4a78-8f1d-db2fc31aec79). This is the identical row bound note 12 records for `census_wall` (`/workspaces/Tessella/docs/research/gilbreath/12-certificate-4e18.md`, line 9).
- The notebook's six sections are: (1) the triangle and its wall, with a check that column 0 is all 1s for the first 2,000 primes; (2) parity as elementary **rule 102** (each cell XORs with its right neighbour); (3) "Powers of two let you jump" — via **Lucas's theorem** a far row is an XOR over binary submasks, making distant rows cheap; (4) "One odd cell lowers a cap" — if a window's heights are at most h + 1 and it contains an odd ancestor at most h, descendants stay at most h, applied **736 times** to bring the cap from **737** down to 1; (5) "The weakest window" — the tightest of **7,484,453** windows has **12 odd cells out of 64**, rebuilt directly from primes near 3.4 × 10¹⁸; (6) a summary table — [Wolfram Cloud notebook](https://www.wolframcloud.com/obj/c476eb85-57e1-4a78-8f1d-db2fc31aec79)
- The summary table gives: stride **2⁴³**, **736 tiers × 10,178 blocks**, **10,800 prime neighborhoods**, fewest odd cells **12 of 64**, and the Lean theorem name **`Gilbreath.SponaugleGap1476.census_wall`** — [Wolfram Cloud notebook](https://www.wolframcloud.com/obj/c476eb85-57e1-4a78-8f1d-db2fc31aec79)
- The starting cap **737** is derived from the largest prime gap below 4 × 10¹⁸ being **1,476** — [Wolfram Cloud notebook](https://www.wolframcloud.com/obj/c476eb85-57e1-4a78-8f1d-db2fc31aec79)
- The notebook names three published inputs the deduction relies on: **Jeff Sponaugle's computation of the triangle for primes below 2.4 × 10¹⁷**, the **Oliveira e Silva–Herzog–Pardi prime gap census**, and **their prime counts up to 4 × 10¹⁸** — [Wolfram Cloud notebook](https://www.wolframcloud.com/obj/c476eb85-57e1-4a78-8f1d-db2fc31aec79)
- Note 12 independently lists, as kernel-checked: "the parentage lemma (the max-height case of Chase–Hunter–Tao Lemma 3.8), the Rule 102 parity identity, the 2^k jump, and the 736-tier × 10,178-block induction", with axioms `propext`, `Classical.choice`, `Quot.sound`, no Mathlib and no `native_decide` (`/workspaces/Tessella/docs/research/gilbreath/12-certificate-4e18.md`, line 21).
- Note 12 lists, as hypotheses vouched for outside Lean: `early` and `oldCut` (Sponaugle's logs, the heaviest trusted input, a depth claim over 6 × 10¹⁵ positions nobody else has computed), `gaps` (every half-gap through π(4 × 10¹⁸) between 1 and 738, from the Oliveira e Silva–Herzog–Pardi census), `launchGaps` (≤ 624 below 3 × 10¹⁷), and `witnesses` (7,484,453 parity words of 64 cells at rows n·2⁴³, each nonzero) (`/workspaces/Tessella/docs/research/gilbreath/12-certificate-4e18.md`, lines 11–20).
- Note 12 also re-verified the 7,484,453 parity words from the released shards with its own script, finding none empty and minimum weight **12**, and rebuilt all five Lean modules on Lean 4.14.0 with only the three standard axioms (`/workspaces/Tessella/docs/research/gilbreath/12-certificate-4e18.md`, lines 27–29).

### Inferences

- **Two facts the post adds to note 12.** (a) The fully qualified Lean theorem name
  `Gilbreath.SponaugleGap1476.census_wall` — note 12 writes only `census_wall`. (b) The cap chain
  `737 = 1476/2 − 1`, i.e. the tier count 736 is derived from the largest prime gap 1,476 below
  4 × 10¹⁸. This cross-checks note 12's `gaps` hypothesis (half-gaps ≤ 738 = 1476/2) arithmetically:
  the two independent descriptions agree, which is mild positive evidence that note 12 read the
  repo correctly.
- **Nothing else is new.** The 2^k jump via Lucas, the rule-102 parity identity, the one-odd-cell
  cap lowering, the 736 × 10,178 induction, the 10,800 neighborhoods, the 7,484,453 parity-word
  witnesses and the minimum weight 12 are all already in note 12. There are no further ranges
  beyond 4 × 10¹⁸, no method details note 12 lacks, and no discussion whatsoever.
- **[RETRACTED 24 Dec 2026 — the repository was never opened when this was written. Its
  `certificate.json` carries a machine-readable `scope` field stating the same boundary note 12
  states, and hashes every input, each Lean source and the `lean` binary. The post's *title*
  overstates; the artifact does not.]** ~~The Lean/trusted boundary is stated less honestly in the post than in note 12.~~ The post's
  title and the repo blurb say "Lean verified proof ... for all primes below 4 × 10¹⁸"; the
  notebook says only that "the deduction relies on three published inputs". Neither says that
  Lean never defines the primes and that every numerical fact about them enters as a hypothesis.
  Note 12's framing ("the Lean proof is sound but it is only the deduction step") is the accurate
  one and should not be softened on the strength of this post.
- **One small attribution discrepancy.** The notebook attributes the prime counts to
  Oliveira e Silva–Herzog–Pardi; note 12's `witnesses` row attributes the prime ranks to this
  project's audit of primecount (re-audited with Deléglise–Rivat) plus primesieve residues and an
  independent C++ re-sieve. These are different layers (published π(x) values versus per-window
  ranks) and are probably compatible, but the notebook's three-input summary omits the rank audit
  that note 12 flags as one of the certificate's two weaker points.

### Gaps

- **A corpus correction is needed in note 06.** Note 06 (line 9) reports Steph Prime's
  "Rule 102 applied to Gilbreath's Conjecture" as a **Lean Zulip** thread in `#maths` (12 Dec)
  with no replies, while note 12 (line 75) says the Zulip thread could not be found in the public
  archive. The post that actually exists at that title and date is on **Wolfram Community**, not
  Zulip. Either note 06 mis-attributed the venue, or there are two posts and only the Wolfram one
  is reachable. I could not resolve which; note 06's venue claim should be treated as unverified.
- I did not re-clone or re-audit the GitHub repository in this pass; the Lean/trusted split
  reported here is note 12's, re-stated.

## Q3. Yi Yu: precise statements, hypotheses, strength

### Takeaway

The note proves two things about the prime Gilbreath array. **Part 1** (finite-mask recurrence):
for every interior column and every nonzero finite F₂ mask, the masked combination of
halved-entries-mod-2 takes both values infinitely often down the column; in particular no interior
column is eventually periodic mod 4. **Part 2** (conditional bound transfer): a finite limsup M in
one interior column bounds every interior column to its left by M and column 0 by M − 1, so an
eventual {0, 2} bound in **any one** interior column implies the first column is eventually 1.
Part 1's object is **exactly the corpus's existing half-gap parity triangle**; part 2 is new to the
corpus. Neither part gives any quantitative run-length control, so **neither feeds the
Chase–Hunter–Tao criterion**.

### Cited Findings — setup and exact statements

All quotations are from the [LaTeX source](https://zenodo.org/records/24700471/files/ext_wikipedia_gilbreath_gilbreath_conjecture_sc.tex) of the Zenodo note.

- Array: `d⁰(j) = p_j`, `d^{k+1}(j) = |d^k(j+1) − d^k(j)|`, conjecture `d^k(0) = 1` for all k ≥ 1.
  For k ≥ 1, `d^k(0)` is odd and all `d^k(j)` with j ≥ 1 are even. **Definition:
  `b_k(j) = d^k(j)/2 mod 2` for k, j ≥ 1.**
- **Theorem, part 1 (verbatim statement):** "For every \(j\ge 1\) and every nonzero finite mask
  \((a_0,\ldots,a_r)\in\mathbb F_2^{r+1}\), the sequence \(\sum_{i=0}^r a_i b_k(j+i)\), \(k\ge 1\),
  takes both values infinitely often. In particular, no fixed interior column is eventually
  periodic modulo \(4\)."
- **Theorem, part 2 (verbatim statement):** "If \(M=\limsup_{k\to\infty}d^k(j)<\infty\) for some
  \(j\ge 1\), then \(\limsup_{k\to\infty}d^k(i)\le M\) \((1\le i\le j)\),
  \(\limsup_{k\to\infty}d^k(0)\le M-1\). In particular, an eventual \(\{0,2\}\) bound in any one
  fixed interior column implies \(d^k(0)=1\) for all sufficiently large \(k\), **without any bound
  assumed in the intervening columns**."
- "The full conjecture remains open." (abstract)

### Cited Findings — what the quantifiers actually mean

- "Which masks": every nonzero `A(z) = Σ a_i z^i` over F₂, arbitrary finite degree r.
- "Which position": any fixed interior column `j ≥ 1`; the mask reads columns j … j+r of the
  same row.
- "Which sequence": the index that varies is the **row** k, not the column. The statement is
  **vertical** — down a fixed column, as k → ∞.
- "Takes both values infinitely often": the F₂-valued sequence `c_k = Σ a_i b_k(j+i)` is 0 for
  infinitely many k and 1 for infinitely many k. The proof derives this by contradiction from
  `c_k` being *eventually constant*; there is **no density, no frequency and no effective bound**
  on where the value changes.
- Single-bit corollary (mask = `(1)`): for every j ≥ 1, `d^k(j) ≡ 2 (mod 4)` for infinitely many k,
  hence `d^k(j) > 0` infinitely often. This is the only consequence part 2 uses.

### Cited Findings — proof method and what it assumes about primes mod 4

- **Step A (arithmetic input).** The note proves from scratch that the residues of the odd primes
  mod 4, *in prime order*, are **not eventually periodic**. Method: let χ be the nonprincipal
  character mod 4; eventual periodicity with period mean μ makes the partial sums of χ(p) − μ
  bounded, so by summation by parts `R(s) = Σ_{p>2}(χ(p) − μ)p^{−s}` is holomorphic on Re s > 0.
  Taking logs of the Euler product for s > 1 gives
  `log L(s,χ) = μ Σ_{p>2} p^{−s} + R(s) + ½ Σ_{p>2} p^{−2s} + Σ_p Σ_{ℓ≥3} χ(p)^ℓ/(ℓ p^{ℓs})`.
  Divergence of Σ 1/p forces **μ = 0**. The identity is then extended to real s > 1/2 (L(s,χ) is
  positive there by pairing terms of `Σ (−1)ⁿ(2n+1)^{−s}`), and as s ↓ 1/2 the square term
  `½ Σ p^{−2s}` diverges while log L, R and the ℓ ≥ 3 double sum stay bounded — contradiction.
- **Step B (linear algebra of rule 102).** With S the spatial shift on j ≥ 1 and `D = 1 + S`
  over F₂: dividing the interior difference rule by two and reducing mod 2 gives
  **`b_{k+1} = D b_k`, `b_k = D^{k−1} b_1`**, "because taking an absolute value does not change a
  residue modulo 2".
- **Step C (mask ⇒ recurrence ⇒ periodicity).** If `c_k = (A(S)b_k)(j)` is constant for k ≥ K,
  then using D + 1 = S, `0 = c_{K+t+1} + c_{K+t} = (D^t q(S) b_1)(j)` with
  **`q(z) = z(1+z)^{K−1} A(z)`**. Since the coefficient of `u(j+t)` in `(D^t u)(j)` is 1 and all
  other indices lie in [j, j+t), induction from `u(j) = 0` gives `u(j+t) = 0` for all t ≥ 0, i.e.
  `q(S)b_1 = 0` on the tail. q ≠ 0 has leading coefficient 1 over F₂, so this is a forward linear
  recurrence with finitely many states ⇒ **b₁ is eventually periodic**.
- **Step D (contradiction).** `p_{n+1} − p_n ≡ 2 b_1(n) (mod 4)` for n ≥ 1; summing over **two**
  periods gives `p_{n+2P} ≡ p_n (mod 4)` eventually, contradicting Step A.
- **Mod-4 non-periodicity as a corollary.** An eventual period P mod 4 in column j gives
  `b_{k+P}(j) + b_k(j) = 0`; since `b_{k+P} = D^P b_k`, the mask with polynomial
  **`(1+z)^P + 1`** (nonzero) would be eventually zero at j — excluded by part 1.
- **Part 2's proof.** Let `y_k` be an interior column eventually bounded by M and `x_k` its left
  neighbour, so `x_{k+1} = |x_k − y_k|`. `[0, M]` is invariant for x once y ≤ M; if x never
  entered it, then `x_{k+1} = x_k − y_k` at every step, and the single-bit case of part 1 makes
  `y_k > 0` infinitely often, so the nonnegative integer decrements sum to infinity, contradicting
  `x_k > M`. Iterate leftwards through column 0; odd parity at column 0 improves M to M − 1. With
  M = 2 the only possible eventual value at column 0 is 1.

### Cited Findings — formalization, review, prior art

- **Not formalized.** "not formalized in Lean" (abstract status line). The `(Wikipedia/Gilbreath.lean)`
  in the title is not a Lean artifact on the record; the record contains only a PDF and a `.tex`.
- **Not peer reviewed.** "no human peer review" (abstract); "There was no human peer review"
  (Provenance).
- **Related work section cites exactly four items**, none from 2026: Shiu, *Strings of congruent
  primes*, J. London Math. Soc. **61** (2000), 359–373 — which the note itself says "is stronger
  than the residue aperiodicity used here"; Lemke Oliver and Soundararajan,
  [arXiv 1603.03720](https://arxiv.org/abs/1603.03720); Odlyzko, *Iterated absolute values of
  differences of consecutive primes*, Math. Comp. **61** (1993), 373–380; and the OEIS Gilbreath
  search.
- The note's own novelty claim is hedged: "We found no earlier statement of either exact assertion,
  but cannot rule out an earlier statement or a stronger Gilbreath-array result implying either
  assertion."

### Inferences

- **The proof reads as correct.** I checked Steps B–D line by line and found no error: the
  identity `D^{K+t} + D^{K+t−1} = D^t(1+S)^{K−1}·S` is right, `q`'s leading coefficient is 1 over
  F₂, the Lucas coefficient of the top index in `D^t` is 1, the two-period sum does give
  `p_{n+2P} ≡ p_n (mod 4)` (one period contributes `2s`, two contribute `4s ≡ 0`), and part 2's
  invariance-plus-divergent-decrements argument is valid. Step A is the classical
  "Σ_p p^{−2s} diverges at s = 1/2 while log L stays bounded" device and looks sound in outline.
  This is my own read-through of an unreviewed AI-generated note, not an endorsement — it has had
  no human referee and I did not formalize any of it.
- **Step A is redundant.** Shiu (2000), which the note cites, gives arbitrarily long strings of
  consecutive primes in either odd class mod 4; any eventual period of the mod-4 residue word
  would have to consist only of 1s and only of 3s, which is impossible. So the entire L-function
  argument can be replaced by one citation. The note says as much ("stronger than the residue
  aperiodicity used here") but still proves it from scratch.
- **Part 1 is weak in exactly the way the key question suspects.** It is an "infinitely often"
  statement **down a column** (k → ∞ at fixed j). Chase–Hunter–Tao Theorem 1.6 needs bounds on
  runs **along a row** (no zero block of length L, no shallow {0, d} block) inside a window of
  prescribed length. Part 1 gives: no density, no frequency, no window, no uniformity in j, and
  no effective k₀. **It yields zero quantitative control on run lengths of zeros** and therefore
  contributes nothing to the CHT hypothesis chain. It does not even bound the length of a single
  vertical zero run in a column.
- **Part 2 is the real content.** It is a genuine, elementary, value-level conditional reduction:
  Gilbreath follows from `limsup_k d^k(j) ≤ 2` for **one** fixed interior column j, with no
  assumption about the columns between j and 0. That hypothesis is still an infinite,
  uncheckable statement — there is no effective bound on when "eventually" starts — so it is a
  reformulation, not a route to a finite certificate. Its interest is structural: it says the
  conjecture is equivalent to a *single-column* boundedness statement, a strictly weaker-looking
  object than a whole-row wall.
- **The two parts are logically coupled**: part 2 is useless without part 1's single-bit case
  (it is what makes `y_k > 0` infinitely often, so that the decrements diverge). So the
  L-function/aperiodicity input is load-bearing for part 2.

### Gaps

- I did **not** re-read Chase–Hunter–Tao ([arXiv 2607.08712](https://arxiv.org/abs/2607.08712)) or
  Muney ([arXiv 2606.23721](https://arxiv.org/abs/2606.23721)) in this pass to confirm that part 2
  is absent from the published literature. The note's own literature search found nothing, but it
  was an AI search with no human check, and it does not cite CHT at all. Treat "part 2 is new"
  as *new relative to this corpus*, with prior art in the wider literature unverified.
- I found no third-party citation, review or critique of the note anywhere.

## Q4. Value-level structure ({0, d} stretches with d even)

### Takeaway

Neither source gives a probe for `{0, d}` stretches with d even. The Wolfram certificate is
parity-only by construction. Yi Yu's part 1 looks like a mod-4 probe but **is the corpus's
existing parity triangle** and still cannot see `{0, d}` with 4 | d. Yi Yu's **part 2 is the one
value-level statement in either source** — it reasons about the integers `d^k(j)` and their
limsups, not residues.

### Cited Findings

- The certificate's shards "store one bit per prime, p mod 4", so "a `{0, d}` case with d even is
  invisible to parity altogether" (`/workspaces/Tessella/docs/research/gilbreath/12-certificate-4e18.md`, line 57).
- Note 24's open work item 1: "The `{0, d}` half needs a value-level probe, not a parity one.
  Mod 4 of the *entries* rather than mod 2 would separate 0 from 2; whether it has a usable step
  law is unexamined." (`/workspaces/Tessella/docs/research/gilbreath/24-mod-four-census.md`, lines 198–199).
- Yi Yu's `b_k(j) = d^k(j)/2 mod 2` satisfies `b_{k+1} = (1 + S) b_k` — rule 102 again — and
  `p_{n+1} − p_n ≡ 2 b_1(n) (mod 4)`, so `b_1(n)` is the parity of the n-th half-gap — [paper .tex source](https://zenodo.org/records/24700471/files/ext_wikipedia_gilbreath_gilbreath_conjecture_sc.tex)
- The corpus's `halfGap_parity` already proves that "row *i* of the half-gap triangle agrees mod 2
  with row *i + 1*" of the primes-mod-4 XOR triangle, and `val_mod_two` that the parity triangle
  is the triangle over the half-gaps mod 2
  (`/workspaces/Tessella/docs/research/gilbreath/24-mod-four-census.md`, lines 14–17;
  `/workspaces/Tessella/docs/research/gilbreath/15-phase-b-obstruction-blocks.md`, lines 258–262).
- The corpus proves `cellwise_avatar_eq_parity`: "parity is the only cellwise avatar of the
  difference step", so the parity census "is the complete linear probe"
  (`/workspaces/Tessella/docs/research/gilbreath/24-mod-four-census.md`, lines 186–189).

### Inferences

- **Note 24's open item 1 is answered, and answered negatively.** Yi Yu's part 1 supplies the
  missing step law: mod 4 of the interior *entries* does have one — halve and reduce mod 2, giving
  rule 102 on the halved triangle, valid because `|x − y| ≡ x + y (mod 2)`. But for the primes
  that halved triangle **is** the half-gap parity triangle the corpus has already censused to
  4,096 rows and 10¹⁰ (note 24). So entries mod 4 carry no information the existing census does
  not. And it still only separates `0 mod 4` from `2 mod 4`: a `{0, d}` stretch with `4 | d` leaves
  no trace. The `{0, d}` half of the band question stays exactly as open as note 24 left it.
- **No contradiction with `cellwise_avatar_eq_parity`.** Yi Yu's map `d ↦ (d/2 mod 2)` is defined
  only on the even interior entries; it is the parity avatar of the *rescaled* triangle, not a
  second cellwise avatar of the difference step. The two statements are consistent.
- Part 2's `[0, M]`-invariance and divergent-decrements argument is value-level and is not a
  parity argument at all — it is the only place in either source where the actual integer values
  do work. But it is conditional on an unverifiable hypothesis, so it does not measure or bound
  any `{0, d}` stretch either.

### Gaps

- Neither source says anything about `{0, d}` run *statistics* at any height. The only quantitative
  `{0, d}` data remains the corpus's own (note 15: stretches reach 36 below 10¹², at most 32 below
  10¹¹).

## Q5. Precise delta against notes 12, 15, 24 — and any contradictions

### Takeaway

**One new item**: Yi Yu's part 2 (column-wise limsup transfer, Gilbreath from an eventual {0, 2}
bound in a single interior column). Everything else in both sources is already in the corpus, in
more detail. **No contradictions found.** Two corpus corrections are warranted, both clerical.

### Cited Findings — what the corpus already has

- Note 12 already has: the 4 × 10¹⁸ certificate's full hypothesis table, the row bound
  95,676,260,903,887,606, the kernel-checked list (parentage lemma, rule 102 parity identity,
  **the 2^k jump**, the 736-tier × 10,178-block induction), the three standard axioms, an
  independent rebuild on Lean 4.14.0, an independent reconstruction of all **7,484,453 parity-word
  witnesses** with minimum weight **12**, the 10,800 shard windows, and the judgement that
  `oldCut` is the heaviest trusted input (`/workspaces/Tessella/docs/research/gilbreath/12-certificate-4e18.md`, lines 5–33).
- Note 15 already has: the deep band is the XOR triangle over the primes' residues mod 4 shifted
  one row; `halfGap_mod_two`, `halfGap_parity`, `halfGap_parity_two_point`; and the **popCount
  grading** — row i is a correlation of order `2^popCount(i+1)` among the mod-4 residues, so the
  band is not uniformly hard (`/workspaces/Tessella/docs/research/gilbreath/15-phase-b-obstruction-blocks.md`, lines 258–300).
- Note 24 already has: the exhaustive mod-4 census of rows 1–4,096 over primes below 10¹⁰ graded
  by correlation order, the run identity, the two-point decay `1/(r log X)` with `c(r) ≈ 0.28` flat
  for 3 ≤ r ≤ 512, the erasure of the mod-4 density structure by about row 1,000 (factor 120 in the
  first 16 rows, under 2 by row 64, at the control by row 1,024), and the cross-check that
  predicts note 12's row-0 variance 13.02 from the measured correlation profile (13.069 / 13.022 /
  13.006 from X = 10⁸, 10⁹, 10¹⁰) (`/workspaces/Tessella/docs/research/gilbreath/24-mod-four-census.md`, lines 1–161).
- Note 20 already considered and **dropped** the Shiu route: "Strings of consecutive primes in one
  class mod 4 (Shiu; Maynard's dense clusters) would give long zero runs in the deep band
  unconditionally. They are far too short: strings reach about log log x, while to lie below the
  collapse row they would have to exceed D_s ≈ 1.7·H_s, which is about log² x under Cramér."
  (`/workspaces/Tessella/docs/research/gilbreath/20-deterministic-criterion.md`, line 215).
- Note 06 already lists the Zenodo item, but with no content: "Yi Yu (zenodo, 30 Nov, not
  formalized)" (`/workspaces/Tessella/docs/research/gilbreath/06-who-else-is-working.md`, line 46).
- Note 06 already lists "vincentkoc/solved-conjectures PR 1180 (columns are not automatic
  sequences, partly in Lean)" (`/workspaces/Tessella/docs/research/gilbreath/06-who-else-is-working.md`, line 19).

### Inferences — the delta

**New to the corpus (one item):**

1. **Yi Yu part 2, the conditional bound transfer.** `limsup_k d^k(j) = M < ∞` for one interior
   j ⇒ `limsup_k d^k(i) ≤ M` for 1 ≤ i ≤ j and `limsup_k d^k(0) ≤ M − 1`; hence an eventual
   {0, 2} bound in **any one** interior column, with nothing assumed in between, gives Gilbreath
   eventually. Nothing in the corpus is column-wise: a grep for `limsup` across all 25 notes finds
   only an unrelated Borel–Cantelli remark in note 08, and the corpus's own wall results
   (`wall_invariant`, `gilbreath_of_wall`, `wall_prefix`) are **row-wise**. The proof is three
   lines and uses only `[0, M]`-invariance plus divergent decrements.

**Marginal additions (two items, both small):**

2. The fully qualified Lean name `Gilbreath.SponaugleGap1476.census_wall` and the cap chain
   `737 = 1476/2 − 1` (Wolfram notebook), which arithmetically cross-check note 12's `gaps`
   hypothesis of half-gaps ≤ 738.
3. Two classical references not in note 03's reading list: **Shiu, J. London Math. Soc. 61 (2000),
   359–373** (cited only in note 20's prose, not in the reading list) and **Lemke Oliver–Soundararajan,
   [arXiv 1603.03720](https://arxiv.org/abs/1603.03720)** (the bias is discussed in notes 12 and 24
   but the paper is not listed in note 03). Odlyzko Math. Comp. 61 (1993) is already in note 03,
   line 63.

**Answers an open question negatively (one item):**

4. Note 24's open item 1 — "mod 4 of the *entries* ... whether it has a usable step law is
   unexamined" — is answered by Yi Yu's `b_{k+1} = (1+S)b_k`: the step law exists and is rule 102
   on the halved entries, but for the primes that object **is** the corpus's half-gap parity
   triangle, so it is not a new probe, and `{0, d}` with `4 | d` remains invisible. This closes
   the item rather than opening a line of work.

**Not new (everything else):** the 2^k jump via Lucas, rule 102 as the parity automaton, the
one-odd-cell cap lowering, the 736 × 10,178 induction, the 10,800 neighborhoods, the 7,484,453
witnesses, the minimum weight 12, the certificate's trusted-input structure, the identification of
the parity triangle with the primes-mod-4 XOR triangle, and the aperiodicity of the primes mod 4
(a known consequence of Shiu 2000, which note 20 already weighs).

**Contradictions: none found.** Specifically:
- Yi Yu's parity recurrence agrees with the corpus's `val_mod_two` / `halfGap_parity`.
- Yi Yu's halved-mod-2 map does not contradict `cellwise_avatar_eq_parity` (it is parity of a
  rescaled triangle, not a second avatar).
- The notebook's gap figure 1,476 and cap 737 agree with note 12's half-gap bound 738.
- The notebook's row bound and tier/block counts agree with note 12 exactly.

**Two corpus corrections warranted:**
- Note 06 line 9 places Steph Prime's post on **Lean Zulip** `#maths`; the post that exists is on
  **Wolfram Community** (12 Dec 2026). Venue should be corrected or marked unverified.
- Note 06 line 46 lists Yi Yu with no content; it can now carry the two theorem statements and
  the AI-generated / unreviewed flag.

### Gaps — late-2026 work cited by these sources that notes 03/06 miss

- **None.** The Wolfram post cites only the GitHub repo already reviewed in note 12. Yi Yu cites
  four items, the most recent being arXiv 1603.03720 (2016) — and **does not cite Chase–Hunter–Tao
  at all**, which for a 30 November 2026 note on the Gilbreath array is a notable omission and a
  reason to doubt the thoroughness of its literature search.
- A possible prior-art overlap I could not check: note 06 lists `vincentkoc/solved-conjectures`
  PR 1180, "columns are not automatic sequences, partly in Lean". Non-automaticity of a column is
  in the same family as Yi Yu's part 1 (and is strictly stronger than non-eventual-periodicity of
  that column). I did not fetch that PR, so whether it subsumes Yi Yu part 1 is open. Yi Yu's
  30 November date predates the 1 December wave of activity the corpus catalogues.
- Whether any of the agent-swarm repositories note 06 flags as noise
  (`lefttosolve2/open-math-agents`, `lean4human`, `the-omega-institute`) already contains part 2
  as a stated lemma, I did not check.

## Provenance flags (for the report writer)

- The Wolfram post is a **self-published announcement**; its substance is a Wolfram Cloud notebook
  and a GitHub repository. The repository's Lean proof is real and was independently rebuilt by
  this project (note 12), but the headline "Lean verified proof for all primes below 4 × 10¹⁸"
  describes a **conditional** theorem whose arithmetic hypotheses are checked outside Lean.
- The Zenodo note is **AI-generated** (Claude Opus 5.5, gpt-6.2-sol, gpt-6.2-astra in an automated
  pipeline), **AI-reviewed only**, **not formalized**, and **not peer reviewed**, by its own
  statement in two separate places. Its mathematics survived my own read-through, but it should be
  cited as an unreviewed preprint, and part 2 should be independently re-proved (it is short enough
  to formalize directly) before any use in the corpus or a chapter.
- Local files used in this pass (scratch, not durable):
  `/tmp/claude-1000/-workspaces-Tessella/6bfd719d-a407-54c4-bc6c-e65288ab3a60/scratchpad/yiyu/paper.tex`
  and `/tmp/claude-1000/-workspaces-Tessella/6bfd719d-a407-54c4-bc6c-e65288ab3a60/scratchpad/yiyu/paper.pdf`.
