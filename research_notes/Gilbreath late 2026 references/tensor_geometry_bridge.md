# Arithmetic tensor geometry (late 2026) and whether it bridges to Gilbreath's conjecture

> **CORRECTION, 24 December 2026 (revised later the same day — the first revision was also
> wrong).** Two things are true at once, and this file and its first correction each got one
> of them. (1) **This file was right about arXiv.** arXiv 2612.01637 *is* Bolotov–Munyaev–
> Osipov–Smirnov, *Inhomogeneity-induced stabilization of two-cluster chimera states in the
> Kuramoto-Battogtokh model*, 1 December 2026 — confirmed from the arXiv API. (2) **This file
> was wrong that no Eto paper exists.** *Reading OpenAI's Proof of the Extended Riemann
> Hypothesis: An Introduction to Arithmetic Tensor Geometry*, by **Tokuhiro Eto**, 13 December
> 2026, is real; the user supplied the PDF. Its identifier is a **hexagonmath.org** one, not an
> arXiv one — the PDF embeds `MathLakeRecordURL (https://hexagonmath.org/abs/2612.01637v1)`,
> and hexagonmath uses arXiv's `YYMM.NNNNN` format, which is what made the two collide. So the
> "fabricated citation" conclusion below must be disregarded, while this file's arXiv lookup
> should not be. The hexagon record labels the paper "Primarily AI-generated text" with "Human
> understanding: some parts", on top of its own §12 disclosure. The paper confirms this file's
> description of the framework — mean-width leg placement, `H` as a soft logarithmic rank
> whose temperature is the spread of the legs, finite-place functionals tied to archimedean
> size by a product formula — so the four transfer-failure arguments stand on their own
> merits, but they must not be presented as reinforced by a fabrication that did not occur.
> Eto's §10, on verification scope and faithfulness, is the most useful part of the paper
> for this project and is not covered below.

Researched 24 December 2026. Every claim below is tagged **[verified]** (read in a
primary source), **[source's claim]** (the source asserts it; not independently
checked), or **[my inference]** / **[my computation]** (reasoning or arithmetic
done here, not from any source). Two small computations were run locally; their
scripts are in the session scratchpad and their outputs are quoted inline.

**Bottom line up front: no credible bridge found.** Arithmetic tensor geometry is
real and non-trivial, but its theorem is a lower bound on the *wire cost of
decomposing tensor powers of a fixed tensor placed at planar sites*. An
iterated-absolute-difference triangle supplies none of the three objects that
hypothesis quantifies over (a fixed tensor, a site geometry, a tensor power), and
the one apparent point of contact — a 2-adic divisibility condition on the error
term — is a coincidence in the choice of base, not a shared mechanism. The
sources the assignment named are also partly fictitious: arXiv 2612.01637 is a
paper about chimera states in coupled oscillators, and no paper by "T. Eto"
introducing the subject could be found.

---

## Q1. Do the sources exist and say what is described?

### Takeaway

Two of the four named sources check out (the `openai/math` repository including
`history.md`, and Strassen's asymptotic spectrum as the acknowledged
foundation); one is real but inaccessible to automated fetch (the Medium piece);
and one is plainly misdescribed — arXiv 2612.01637 is a nonlinear-dynamics paper
with no connection to the subject, and there is no "T. Eto" introduction. A
separate arXiv item that *does* carry the phrase in its title (2612.21913) looks
like low-quality derivative work, not a primary source.

### Cited Findings

- **[verified] The `openai/math` preprint exists.** `preprints/Arithmetic-tensor-geometry-December-11-2026/README.md` is real. Publisher: OpenAI; "December 11, 2026 edition"; **authors listed only as "OpenAI", with no individual named**. BibTeX key `OAI:Arithmetic-tensor-geometry-December-11-2026` — [openai/math README](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md)
- **[verified] Its own one-line definition.** The README describes the subject as "the study of tensors that share an index among several points in a plane", asking how much information ("wire") is needed to reproduce that shared index "when two kinds of error are allowed: one small in Euclidean norm, and one divisible by a large power of two." — [openai/math README](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md)
- **[verified] Its stated main result.** "Each shared index contributes half the perimeter of the convex hull of its points, multiplied by the binary logarithm of the number of possible index values." The README states **no other theorems**, says **nothing about functionals**, says **nothing about a prime-local valuation view**, and says **nothing about Lean verification**. Its application is to an "adelic comparison theorem" over a number field and its completions. — [openai/math README](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md)
- **[verified] `history.md` exists and tracks the described batches.** Entries read (newest first): **19 Dec 2026** BSD / Tate–Shafarevich (family 386); **14 Dec 2026** Beal's conjecture and powerful progressions (family 385), which includes *Simultaneous adelic comparison and arithmetic tensor geometry* and *Absolute spectral height inequalities on the projective line*, and which "develop[s] arithmetic tensor geometry further"; **12 Dec 2026** Transcendence (family 382, eight manuscripts: *Arithmetic tensor geometry*, *Adelic comparison for tensors and Hodge filtrations*, *Monodromy and algebraic relations among periods*, *Schanuel's conjecture*, Mumford–Tate, odd zeta values, Leopoldt and Gross–Kuz'min, *The p-adic Schanuel conjecture*), Diophantine problems (family 383: abc, Vojta/Bombieri–Lang, Zilber–Pink) and **The extended Riemann hypothesis for Dedekind zeta functions** (family 384); **24 Nov 2026** *Euclidean tensor geometry and its applications to complexity and combinatorics* (family 379: Euclidean geometry in the asymptotic spectrum of tensors, Valiant hierarchy separation, circuit lower bounds for Hamiltonian cycle and the permanent, logarithmic exponent of the finite Fourier transform and of integer multiplication on tapes, "the matrix multiplication exponent is nine fourths", an exponential sunflower bound). — [openai/math history.md](https://github.com/openai/math/blob/main/history.md)
- **[verified] So the transcendence/Schanuel/ERH framing in the assignment is accurate**, and so is the lineage: arithmetic tensor geometry (Dec 2026) is the arithmetic refinement of *Euclidean* tensor geometry (Nov 2026), which is explicitly a complexity-theory family. — [openai/math history.md](https://github.com/openai/math/blob/main/history.md)
- **[verified, negative] arXiv 2612.01637 is not what the assignment says.** It is *Inhomogeneity-induced stabilization of two-cluster chimera states in the Kuramoto-Battogtokh model*, by M. I. Bolotov, V. O. Munyaev, G. V. Osipov and L. A. Smirnov, submitted 1 December 2026, in nlin.PS. It is about chimera states in nonlocally coupled phase oscillators. **It is not by T. Eto and has nothing to do with tensors, arithmetic or complexity.** — [arXiv 2612.01637](https://arxiv.org/abs/2612.01637)
- **[verified, negative] No "T. Eto" introduction found.** A targeted search returned no arXiv paper by Eto on the subject; the closest hits were Sharipov's *Quick introduction to tensor analysis* (math/0403252) and Gesmundo's *Geometry of Tensors: Open problems and research directions* (arXiv:2304.10570), neither of which is about arithmetic tensor geometry. — [search result set](https://mathworld.wolfram.com/ArithmeticTensorGeometry.html)
- **[verified] There is a genuine arXiv item with the phrase in its title, and it is weak.** *Arithmetic Tensor Geometry and the Cost of Sharing Information*, **Pengbin Feng**, submitted 14 December 2026, **listed under stat.AP**, ~142 pages, single version. Its abstract opens with three people on the corners of a unit equilateral triangle sharing one bit at a per-bit cost tending to 3/2; it "works within OpenAI's arithmetic tensor geometry"; it ends by "linking path averaging to the heat equation" and interpreting a gap as excess expected log loss. It **compares** its size/divisibility material "to proposed proofs of the abc conjecture, the extended Riemann hypothesis, and Schanuel's conjecture" — it does not claim those results. — [arXiv 2612.21913](https://arxiv.org/abs/2612.21913)
- **[verified] The Medium article by Don Gunter is real but could not be read.** `medium.com/@rantnrave31/taking-arithmetic-tensor-geometry-apart-3122f2d92d75` appears in search results under the title *Taking Arithmetic Tensor Geometry Apart*, but the fetch returned **HTTP 403 Forbidden**. Its contents are therefore unverified here. — fetch of [the Medium URL](https://medium.com/@rantnrave31/taking-arithmetic-tensor-geometry-apart-3122f2d92d75) returned 403
- **[verified] Strassen's asymptotic spectrum is the acknowledged classical foundation, and Quanta names it as central.** Strassen introduced the asymptotic spectrum of tensors in 1986 to study asymptotic restriction, out of his matrix-multiplication work; his *support functionals* are spectral points only for "oblique" tensors, a strict subfamily. Christandl–Vrana–Zuiddam's *Universal points in the asymptotic spectrum of tensors* (STOC 2018; J. AMS) introduced the **quantum functionals**, the first non-trivial *universal* spectral points over ℂ, after the problem had been open for thirty-plus years; they characterise asymptotic slice rank and reprove the cap-set results. — [arXiv 1709.07851](https://arxiv.org/abs/1709.07851); Quanta describes "Volker Strassen's late-1980s work on tensors" as "central to the techniques used" — [Quanta, 21 Dec 2026](https://www.quantamagazine.org/updates/transformation/openai-claims-another-millennium-prize-problem/)

### Inferences

- **[my inference]** The description the assignment was given ("T. Eto's introduction, arXiv 2612.01637") is confabulated: the arXiv number resolves to an unrelated real paper, and the author does not exist in this literature. This is the signature of an AI-generated summary that invented a plausible citation. It is a strong reason to discount the rest of that summary, including its Gilbreath claim.
- **[my inference]** arXiv 2612.21913 (Feng) should not be treated as a source on what arithmetic tensor geometry *is*. A 142-page single-author submission filed to **stat.AP** that mixes information-sharing cost, memory retrieval, the heat equation and log loss, and name-checks abc/ERH/Schanuel, is far outside the norms of either number theory or algebraic complexity. Cite the `openai/math` README instead.
- **[my inference]** The primary texts are deliberately terse. Neither the README nor the MathWorld entry mentions "functionals" or a "prime-local valuation view" by those names. Those phrases in the assignment are most likely the summariser's paraphrase of (a) the asymptotic-spectrum points that price shared indices and (b) the 2-adic divisibility condition on the error term. Both have real referents; neither is a named object in the sources I could read.

### Gaps

- The Medium article's content (403). Its critical assessment could not be read.
- I did not read the 896-page manuscript or `build/main.tex`. All theorem statements below are at second hand from the README and MathWorld.
- Quotes attributed to **David Loeffler** ("It really doesn't seem to use any of the methods of contemporary number theory at all") and **Michael Harris** ("the kind of theory anyone will want to study") surfaced in a search-result aggregation but **are not in the Quanta piece I fetched**, and I could not locate their primary source. Treat them as unattributed.

---

## Q2. What exactly is a "tensor bound" here, and could a difference triangle satisfy its hypotheses?

### Takeaway

The bound is a lower bound on the *wire cost of approximately decomposing the
n-th tensor power of a fixed tensor whose legs sit at planar sites*, where the
approximation may err by a Frobenius-small term plus a term divisible by a high
power of 2. A difference triangle has no fixed tensor, no sites, no shared
index and no tensor power, so there is nothing to feed the hypothesis; and in the
model's own units the Gilbreath step prices out trivially.

### Cited Findings

- **[verified] The cost model, precisely.** A diagonal tensor shares one index taking *d* values among a non-empty subset of finitely many **planar sites**; its cost is **log₂(d) × half the perimeter of the convex hull of those sites** (for a segment, its length; for a single site, zero). A *wire* shares an index between two sites at distance *l* and costs *l·log₂(d)* — a wire of length 3 with a four-valued index costs 6. For a tensor product *Y* of diagonal tensors with independent indices, *w(Y)* is the sum of the costs. — [MathWorld, Arithmetic Tensor Geometry](https://mathworld.wolfram.com/ArithmeticTensorGeometry.html)
- **[verified] Theorem 1.1 as summarised by MathWorld.** Assume `Y^{⊗n} = Z_n + G_n + L_n` where `Z_n` has entries in `2^{−b_n}ℤ`, `G_n` has entries in `2^{q_n}ℤ`, with integers `b_n ≥ 0`, `q_n ≥ 1` and `b_n/q_n → 0`; assume `‖L_n‖_F / ‖Y‖_F^n → 0`. If `Z_n` is a sum of `2^{o(n)}` images of wire products under separate complex linear maps at the sites, then **at least one wire product costs `n·w(Y) − o(n)` or more**. Corollary 1.2: for a unit equilateral triangle (hull perimeter 3, binary index shared by all three vertices, so `w(Y) = 3/2`), some summand for *n* copies costs at least `3n/2 − o(n)`. — [MathWorld](https://mathworld.wolfram.com/ArithmeticTensorGeometry.html)
- **[verified] The "prime-local valuation view" is exactly the `2^{q_n}ℤ` hypothesis.** The README's "two kinds of error ... one small in Euclidean norm, and one divisible by a large power of two" is the informal version of `L_n` (Frobenius-small) and `G_n` (2-adically small). — [openai/math README](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md); [MathWorld](https://mathworld.wolfram.com/ArithmeticTensorGeometry.html)
- **[verified] The complexity ↔ number theory link claim is broadly right in shape, and is what the number theorists single out.** The November family applies Euclidean tensor geometry to Valiant's hierarchy, circuit lower bounds for the permanent and Hamiltonian cycle, integer multiplication on tapes, and the matrix multiplication exponent; the December families apply the arithmetic version to Schanuel, p-adic Schanuel, periods/monodromy, abc, ERH, and "absolute spectral height inequalities on the projective line." Samit Dasgupta (Duke): the technique "brings deep ideas from complexity theory into arithmetic geometry and number theory", and the connection between the two is "a complete shock to many number theorists." — [openai/math history.md](https://github.com/openai/math/blob/main/history.md); [Quanta, 21 Dec 2026](https://www.quantamagazine.org/updates/transformation/openai-claims-another-millennium-prize-problem/)
- **[verified, important] "Height" and "period" in this literature are *not* dynamical.** The family-382/385 titles are *Monodromy and algebraic relations among periods* and *Absolute spectral height inequalities on the projective line*. In that setting a **period** is a period in the Kontsevich–Zagier / transcendence sense (an integral of an algebraic form), and a **height** is a Weil/Arakelov height on a variety. — [openai/math history.md](https://github.com/openai/math/blob/main/history.md)

### Inferences

- **[my inference] The "period" equivocation is the load-bearing error in the suggestion.** The Ducci and Gilbreath literature's "period" is the eventual period of a dynamical orbit under an integer map. Arithmetic tensor geometry's "period" is a transcendence-theoretic integral. A "period bound" in one sense tells you nothing whatever about the other. Any summary that moves from "arithmetic tensor geometry gives period bounds" to "therefore it bears on iterated-difference cascades" has equivocated on that word.
- **[my inference] The hypothesis of Theorem 1.1 cannot be instantiated.** It quantifies over (i) a *fixed* tensor *Y*, (ii) a placement of its legs at *planar sites*, (iii) its *tensor powers* `Y^{⊗n}`, and (iv) decompositions of `Y^{⊗n}` into few wire products. The Gilbreath object is the orbit of one map `F(x)_i = |x_i − x_{i+1}|` on `ℕ^ℕ`. The index *n* there is iteration depth, not a tensor power; `F^{[n]}` is a composition, not a Kronecker power, and composition and tensor product behave entirely differently under restriction. There is no shared index, because the rule has locality radius 1 and reuses nothing.
- **[my computation / my inference] In the model's own units the step is priced trivially.** The Gilbreath local rule has exactly two sites (cell *i* and cell *i+1*) and one index of `D+1` values. Two sites have convex hull a segment of length 1, so half-perimeter = 1 and `w = log₂(D+1)` per step. The theorem then asserts a wire cost of at least `n·log₂(D+1) − o(n)`, which is the trivial count of how many cells the backward light cone reads. The whole difficulty of Gilbreath — the *sign pattern*, not the information flow — is invisible to a cost that depends only on geometry and alphabet size.
- **[my inference] The 2-adic contact is coincidental.** Arithmetic tensor geometry's 2 is a base chosen for a divisibility-type error term (`G_n ∈ 2^{q_n}ℤ`); the Gilbreath 2 comes from `|x − y| ≡ x + y (mod 2)`. The two 2s have no common mechanism. Treating their agreement as evidence of a bridge would be numerology.

### Gaps

- I did not verify whether `Z_n`/`G_n` admit a composition-style (as opposed to tensor-power) variant somewhere in the 896-page manuscript. If such a variant exists it would be the only place worth re-checking; nothing in the README, MathWorld or `history.md` suggests it does.
- Whether any paper in families 379–386 cites prime gaps, difference triangles, Ducci sequences or Proth: not found in the entries read, but I did not grep the full repository, so this is absence of evidence rather than verified absence.

---

## Q2b. What is Lean-verified, and what is the community's assessment as of 24 Dec 2026?

### Takeaway

Formal verification is real and substantial in volume but, by the sources'
own admission, **does not cover the general tensor bounds that are the
mathematical heart of arithmetic tensor geometry**; the human-readable
arguments are not yet reviewed, and named number theorists range from
"deepest discovery in years" to open scepticism.

### Cited Findings

- **[verified] The decisive caveat.** MathWorld states flatly: "the accompanying Lean results do not establish this general tensor bound." It does not say which other parts are formalized. — [MathWorld](https://mathworld.wolfram.com/ArithmeticTensorGeometry.html)
- **[verified] Scale of the formalization and the review status.** The BSD-family manuscript is **896 pages** and shipped with a Lean formal proof of **nearly 2.1 million lines**, independently verified (as a Lean artefact) by **Andrew Sutherland** (MIT) "among others"; but experts "have not yet had time to unpack the proof in detail", so the human-readable proof has not been fully reviewed. Quanta does not report whether the Lean proof covers every part of the argument. — [Quanta, Konstantin Kakaes, 21 Dec 2026](https://www.quantamagazine.org/updates/transformation/openai-claims-another-millennium-prize-problem/)
- **[verified] Enthusiastic assessments, named.** Samit Dasgupta (Duke): "I certainly do not claim to understand arithmetic tensor geometry, or how it has been used to obtain such fantastic results"; "I think that AI deserves the lion's share of the credit for developing a groundbreaking technique"; "This is theory-building at the highest level." Bartosz Naskręcki (Adam Mickiewicz University): "I would say that it's the deepest discovery in number theory in many years." — [Quanta, 21 Dec 2026](https://www.quantamagazine.org/updates/transformation/openai-claims-another-millennium-prize-problem/)
- **[verified] Promotional framing exists and should be discounted.** OpenAI co-founder Wojciech Zaremba called arithmetic tensor geometry "a Move 37", comparing it to AlphaGo. — [OfficeChai](https://officechai.com/ai/arithmetic-tensor-geometry-is-a-move-37-openai-co-founder-wojciech-zaremba-on-the-new-math-behind-openais-riemann-and-abc-claims/)
- **[verified] The project has a track record of withdrawals.** `history.md`, 7 October 2026: three manuscripts withdrawn because "a sign error invalidates a stabilization-trace cancellation argument" (*Algebraicity of Weil classes on split abelian eightfolds*, *Algebraicity of Kuga–Satake Correspondences for K3 Surfaces*, *The rational Hodge conjecture for products of K3 surfaces*); 14 others received proof repairs; formalization then stood at **300 of 719 top-line results (about 42%)**. The 26 Oct 2026 entry records that an independent working group led by **Impagliazzo, Paturi and Williams** would examine *The Exponential Time Hypothesis is False*, with no conclusion reported. — [openai/math history.md](https://github.com/openai/math/blob/main/history.md)
- **[source's claim, unattributed] Sceptical readings.** A search aggregation reports that critics argue the tensor-geometry paper overlaps existing theory developed since 2010, that some mathematicians criticised the quality of earlier proofs, that John Baez found clear explanations hard to come by, and that there is frustration at the publicity use of such claims. I could not trace these to primary sources and the Loeffler/Harris quotes are **not** in the Quanta article.

### Inferences

- **[my inference]** For the purpose at hand, the formalization caveat is the only one that matters: 2.1 million lines of Lean that do *not* cover the general tensor bound means the part a Gilbreath bridge would need to lean on is precisely the unverified part. A Tessella proof boundary citing arithmetic tensor geometry would have to say so.
- **[my inference]** The 7 October withdrawals were caused by a *sign error*. Gilbreath's entire difficulty is a sign pattern. That is only an irony, not an argument, but it is a fair warning about how much weight the framework can carry.

### Gaps

- No independent mathematical review of Theorems 1.1, 2.1 or 8.1 was found. As of 24 December 2026 the central bound rests on the manuscript alone.

---

## Q3. Is there prior work connecting absolute-difference iteration with tensors, tropical geometry, valuations or circuit complexity?

### Takeaway

For valuations, yes and the answer is destructive: the *p*-adic theory of Ducci
sequences provably collapses onto linear algebra over **F₂**. For tropical
geometry and tensors, no connection exists in either direction. For circuits, the
one apparent hit — Agama's paper — uses "circuit" as an author-coined
combinatorial term, not in the complexity-theoretic sense.

### Cited Findings

- **[verified] *p*-adic Ducci reduces to F₂ⁿ.** "By the ultrametric inequality, the study reduces to the period of the sequence in F₂ⁿ when the terms are integers"; a seed in ℤ_p yields a null sequence with period 1. — [*p*-adic Ducci Sequences: a short note, arXiv 2104.06491](https://arxiv.org/pdf/2104.06491)
- **[verified] Breuer's divisibility.** The period of an integer Ducci sequence is divisible by the period of its reduction mod 2. — [Breuer, *Ducci sequences in higher dimensions*, Integers 7 (2007), #A24](https://scispace.com/pdf/ducci-sequences-in-higher-dimensions-1q0hh3ygge.pdf)
- **[verified] Further *p*-adic and mod-2^l Ducci work exists and stays linear.** *Ducci Matrices in p-adic Context* (2025) studies convergence and periodicity over ℚ_p — [arXiv 2503.04182](https://arxiv.org/pdf/2503.04182); *Values of Ducci Periods for Sequences on ℤ_mⁿ* cites "The Period of Ducci Cycles on ℤ_{2^l} for Tuples of Length 2^k" — [arXiv 2502.03348](https://arxiv.org/pdf/2502.03348). Freedman: for tuples of length a power of 2 the iteration reaches the zero vector.
- **[verified, negative] No Ducci–tropical literature.** A targeted search returned nothing connecting Ducci sequences to tropical algebra. The nearest relevant general facts: max-plus and min-plus are the two conventions, related by negation; **"in tropical linear algebra, there is no obvious subtraction"**, which matters directly for a "max minus min" operation; max-min (fuzzy) linear algebra exists on ordered sets, where `(A^k)_{ij}` is a maximum bottleneck. — search set anchored on [Tropical semiring](https://en.wikipedia.org/wiki/Tropical_semiring) and [arXiv 1904.13169](https://arxiv.org/pdf/1904.13169)
- **[verified] Tropical complexity theory is about (min,+) *circuits*, not about this map.** Jukna: tropical circuit complexity of homogeneous problems coincides with the monotone arithmetic circuit complexity of the corresponding polynomials; for multilinear homogeneous *P*, the (min,+) circuit complexity of the minimization problem is at least the monotone arithmetic complexity of *P*. Tropical rank and Kapranov rank are both NP-hard to compute in general. — [Jukna, *Lower Bounds for Tropical Circuits and Dynamic Programs*, arXiv 1406.3065](https://arxiv.org/pdf/1406.3065); [Jukna, *Tropical Circuit Complexity*](https://web.vu.lt/mif/s.jukna/tropical/index.html)
- **[verified, negative] The one "Gilbreath + circuits" hit is a false friend.** Theophilus Agama, *On the Gap sequence and the Gilbreath conjecture*, arXiv:2104.05258, v1 12 April 2021, v3 revised 5 April 2026. The abstract introduces a "gap sequence", a "path" induced by an "originator" and "associated circuits", studied via the "trace" and "length" of a path. The terminology is author-defined combinatorics, not CS circuit complexity; the abstract says the paper "studies" the conjecture and **claims no proof**. — [arXiv 2104.05258](https://arxiv.org/abs/2104.05258)
- **[verified] Complexity work that does exist on Gilbreath is about verification cost, not lower bounds.** Reported costs include O(n log n) for stopping at the first row with only 0 and 2, and a conditional sub-linear `O_ε(N^{2/3+ε})` word-operation verification given a log²N gap bound plus stabilization and parity hypotheses (the latter from a non-standard source and unverified). Chase–Hunter–Tao note the difficulty of narrowing the gap between a δn lower bound and a 2^{n+1} upper bound. — [arXiv 2607.08712](https://arxiv.org/html/2607.08712v1); [alphaxiv item, unverified](https://www.alphaxiv.org/abs/2612.proth-gilbreath-prime-gap-verification)

### Inferences

- **[my inference] The Ducci result is the most important finding in this whole report, and it is negative.** The *p*-adic theory of exactly the cyclic analogue of the Gilbreath map was studied, and it reduces by the ultrametric inequality to F₂ⁿ. That is the same wall as `cellwise_avatar_eq_parity`, reached independently by a different community. Any 2-adic or ultrametric proposal for Gilbreath should be assumed to collapse onto parity until someone shows exactly where it escapes.
- **[my inference] Ducci period theory cannot transfer anyway, for a type reason.** Ducci periods are the multiplicative order of `I + S` over F₂ on a *finite cyclic* tuple. The Gilbreath object is a *one-sided infinite* orbit with a growing input and no return map. "Period" is not defined for it. The analogy is useful for intuition about the parity layer and useless as machinery.

### Gaps

- I could not read "The Period of Ducci Cycles on ℤ_{2^l} for Tuples of Length 2^k" directly. If anything non-linear exists in Ducci theory it would most likely be there, so it is the one Ducci item worth a follow-up fetch.
- I did not read Agama's full text to confirm the "circuit" definition; the judgement rests on the abstract's vocabulary.

---

## Q4. Which candidate bridge is non-linear, checkable, and Lean-expressible? Ranking and first experiments

### Takeaway

Of the eight candidates, none routed through arithmetic tensor geometry
survives. The only ones that are simultaneously non-linear, finitely checkable
and Lean-expressible are two that have nothing to do with the framework: a
**non-abelian / signed avatar** of the step (which the existing
`cellwise_avatar_eq_parity` does *not* rule out, because that theorem assumes an
abelian target), and the corpus's own open item, a **mod-4 step law on the
entries**. Both are value-level probes of exactly the `{0, d}` blocks that the
parity layer cannot see.

### The three facts on the Gilbreath side that constrain everything (corpus, verified)

- **[verified in repo] `cellwise_avatar_eq_parity`.** A cellwise avatar is a map `f` into an **abelian group** with `f(|x − y|) = f(x)/f(y)`. There is exactly one: `f(n) = f(1)^n` with `f(1)² = 1`, the parity character. "Symmetry of |x − y| forces every value into the 2-torsion, and the relation at y = 1 then fixes f." "The statement covers cellwise avatars, not transforms of a whole row." — `/workspaces/Tessella/docs/research/gilbreath/20-deterministic-criterion.md`, lines 198–205
- **[verified in repo] The triangle is already a linear form in the primes, with the whole difficulty pushed into the signs.** `val e i n = ½·|Σ_j v_j·p_{n+j}|`, with `Σ_j v_j = 0`, `v_j ≡ C(i+1, j) (mod 2)`, `|v_j| ≤ C(i+1, j)`. "No absolute value appears; the whole map sits inside v." At row 120, `max_j |v_j| = 1.12×10¹⁵` and `Σ_j |v_j| = 8.64×10¹⁵` against `max_j C(121,j) = 1.9×10³⁵`; realized coefficients grow like `2^{0.4i}`, so the signs cancel about three fifths of the binomials' binary digits. "The difficulty moves from the absolute value to the sign pattern." — `20-deterministic-criterion.md`, lines 169–193
- **[verified in repo] Parity is the complete linear probe, and the `{0,d}` half is invisible to it.** "Parity cannot tell 0 from 2 or 4, so a `{0, d}` stretch with *d* even leaves no parity trace at all." The mod-4 census finds the linear content "exhausted by about row 1,000". Open work, stated in the corpus: "The `{0, d}` half needs a value-level probe, not a parity one. Mod 4 of the *entries* rather than mod 2 would separate 0 from 2; whether it has a usable step law is unexamined." — `24-mod-four-census.md`, lines 186–199

### Ranking

**1. Non-abelian / signed avatars of the step. [my speculation; not from any source]**
The object on the Gilbreath side: the step map on `ℕ → ℕ`, and maps `f` into a
possibly **non-abelian** group *G*. `cellwise_avatar_eq_parity` assumes *G*
abelian and gets uniqueness from 2-torsion. Drop that and the natural target
appears: in the infinite dihedral group `D_∞ = ℤ ⋊ {±1}`, the reflections
`r_a : x ↦ a − x` satisfy `r_a r_b = translation by (a − b)`, whose absolute
value is exactly the child entry. So `n ↦ r_n` turns one difference step into one
group product, with the absolute value absorbed into inversion. This is
non-linear in the required sense (it is not a cellwise homomorphism into an
abelian group, so the theorem does not apply), it is finitely checkable, and it
is directly Lean-expressible as a statement about `ℕ → ℕ`.
**Honest caveat [my inference]:** this is very likely a group-theoretic
restatement of the signed-Pascal `v`-vector already in note 20 — `D_∞` is
precisely "a translation whose sign is unknown". Its value is therefore most
likely as a *sharpened negative result*: "the dihedral avatar is the only
non-abelian cellwise avatar, up to the obvious ones", which would close the
avatar question completely instead of only for abelian targets.
**First falsifiable experiment:** exhaustively enumerate all maps
`f : {0,…,N} → G` satisfying `f(|x−y|) = f(x)·f(y)^{-1}` (and the inversion-twisted
variant) for every group *G* of order ≤ 32 and `N ≤ 12`, by brute force. The
prediction to falsify is that **every** solution factors through parity or
through the dihedral/translation construction. One non-trivial exception would be
a genuinely new invariant of the step; none would turn `cellwise_avatar_eq_parity`
into a complete classification and is worth a Lean theorem on its own.

**2. Mod-4 (and 2-adically graded) step law on the entries. [corpus open item; my analysis of why it is non-linear]**
Object: the entries themselves, reduced mod 4, as a probe of `{0, d}` blocks with
*d* even. `n ↦ n mod 4` is **not** a cellwise avatar (take `x = 0, y = 1`:
`f(|0−1|) = 1` but `f(0) − f(1) = 3`), so the theorem does not apply.
**[my computation] Why it is delicate:** `|x − y| mod 4` is **not** a function of
`(x mod 4, y mod 4)` alone — it also needs `sign(x − y)`. So mod 4 gives a
*relation*, not a step law: `f(|x−y|) = ±(f(x) − f(y))` in ℤ/4 with the sign set
by the comparison. That is the same sign obstruction as everywhere else, now at a
place where it is small and finite (one bit per cell per step) and where the
target separates 0 from 2.
**First falsifiable experiment:** build the mod-4 analogue of
`workloads/gilbreath/phase-b/modfour.c` — advance the *entries* mod 4 over the
primes with the true signs recorded, and measure (a) whether the sign bit is
statistically independent of the mod-4 state, and (b) the longest run of entries
in `{0, 2}` that the mod-4 trace certifies, against the fair-coin control the
census already uses. The prediction to falsify is that the sign bit is
conditionally uniform given the mod-4 state, which would mean mod 4 carries no
more usable structure than parity plus noise. If the sign bit is *biased*, that
bias is new information about `{0, d}` blocks and is the first value-level probe
the corpus asks for.

**3. 2-adic / ultrametric valuations. Non-linear in form, provably collapsing in substance.**
- **[my computation, 200,000 random pairs] `v₂(|x − y|) = v₂(x − y)` with zero exceptions** — necessarily, since `|x−y| = ±(x−y)` and `±1` is a 2-adic unit. So **one step is 2-adically indistinguishable from the linear step**: the absolute value is a 2-adic isometry and valuations cannot see it at all.
- **[my computation] But valuations are not a closed system.** Comparing the valuation pattern of the abs-difference triangle with that of the signed (Ducci/Pascal) triangle on a random row of 30 entries: rows 0 and 1 agree, **rows 2 onward disagree** at some cell. The ultrametric inequality `v₂(F(x)_i) ≥ min(v₂ x_i, v₂ x_{i+1})` is an *inequality*, strict exactly when the valuations tie, and the sign choice decides what happens in the tie.
- **[my inference]** This is the same wall the Ducci *p*-adic note hits ([arXiv 2104.06491](https://arxiv.org/pdf/2104.06491)). It is not formally killed by `cellwise_avatar_eq_parity` (v₂ is not a homomorphism), but it is killed in practice: the leading 2-adic digit *is* parity, and nothing above it propagates.

**4. Subadditive / monotone functionals under the step. Already in use, no headroom.**
The genuine ones — `max` of a row is non-increasing, and the largest gap loses about 1 per row — are the amplitude-decay arguments the corpus already relies on ("a big gap loses about 1 per row (about 136 after the first 100 primes)", README). Asymptotic-spectrum *spectral points* are monotone under **restriction** and multiplicative under **tensor product**; the Gilbreath step is neither, so Strassen/CVZ functionals have no action here.

**5. Tropical / max-plus. [my computation: decisively not tropically linear.]**
`|x − y| = max(x − y, y − x) = max(x,y) − min(x,y)`, so the step is a tropical
*rational* map needing both max-plus and min-plus, in a semiring where "there is
no obvious subtraction" ([arXiv 1904.13169](https://arxiv.org/pdf/1904.13169)).
Two defining properties of a tropical-linear map `x ↦ A ⊙ x` fail:
- **Homogeneity fails in 20,000 of 20,000 trials.** `F(x + c·1) = F(x)`, i.e. the step is tropically degree **0**, while tropical matrices are degree 1.
- **Monotonicity fails in 11,016 of 20,000 trials** (55%): raising one coordinate can *lower* a child entry. Tropical matrices give monotone maps, so no tropical matrix represents this step at all, and tropical rank theory (which is a theory of matrices) has no object to attach to.

**6. Circuit / communication lower bounds for the head of row *n*. Type mismatch, fatal.**
Object: the function `H_n : ℕ^{n+1} → ℕ` sending `n+1` inputs to the first entry of
row *n*, computable with `n(n+1)/2` absolute differences.
**[my inference] The mismatch is decisive and it also kills arithmetic tensor
geometry wholesale.** A circuit lower bound says: *every* small circuit fails on
*some* input. Gilbreath asserts: `H_n` takes the value 1 on *one specific* input,
the primes. A tight lower bound for `H_n` would be entirely compatible with
`H_n(primes) = 1`, and entirely compatible with its negation. Worst-case
resource lower bounds and single-instance value claims do not speak to each
other, and no amount of sharpening the complexity side changes that.

**7. Tensor / border rank of the abs-diff map. No object.**
`|x − y|` is piecewise linear, not bilinear and not polynomial, so there is no
tensor whose rank one could ask about. Fixing a sign pattern *does* linearise it,
but that is precisely note 20's `v`-vector — the linearisation is only valid once
the signs are known, which is the whole problem. **[my inference]** Any tensor
encoding must either fix the signs (and so be information-equivalent to the known
linear form, subject to the same obstruction) or range over all `2^{n(n+1)/2}`
sign cones — and the corpus proves `every_sign_pattern_occurs` at every depth, so
all of those cones are full-dimensional and "exact methods cannot prune" (README).

**8. Sandpile / nilpotent-group invariants. Abelian, hence pre-empted.**
The abelian sandpile group is abelian by construction; invariants built from it
are cellwise homomorphisms into abelian groups in all the natural encodings, which
is the case `cellwise_avatar_eq_parity` closes. Over ℕ the step is not a group
action, so there is no recurrent-configuration structure to quotient by.

### Gaps

- I did not run experiment 1 or 2; both are cheap and were out of scope for a literature assessment.
- Whether a *whole-row* transform (as opposed to a cellwise avatar) could be non-trivial is explicitly left open by the corpus's own wording and is untouched here.

---

## Q5. What would count as evidence that there is no bridge?

### Takeaway

Most of that evidence is already in hand. The remaining decisive test is
structural, not bibliographic: show that any faithful tensor encoding of the
triangle must fix the sign pattern.

### Cited Findings

- **[verified] The named introduction does not exist** (arXiv 2612.01637 is a chimera-states paper; no T. Eto). — [arXiv 2612.01637](https://arxiv.org/abs/2612.01637)
- **[verified] The central bound is not formally verified.** "The accompanying Lean results do not establish this general tensor bound." — [MathWorld](https://mathworld.wolfram.com/ArithmeticTensorGeometry.html)
- **[verified] The framework's applications are all to heights, periods (integrals), adelic comparison and Diophantine statements over number fields** — not to integer dynamical systems, difference tables, or prime gaps. — [openai/math history.md](https://github.com/openai/math/blob/main/history.md)
- **[verified] The closest prior art on the Gilbreath side collapses to F₂.** — [arXiv 2104.06491](https://arxiv.org/pdf/2104.06491)

### Inferences — the checklist

- **[my inference] Already satisfied (four of six):** (1) the cited introduction is fabricated; (2) the framework's theorem has hypotheses that cannot be instantiated by an iteration, as opposed to a tensor power; (3) in the model's own cost units the step prices at `log₂(D+1)` per step, i.e. trivially; (4) the independent *p*-adic study of the cyclic analogue reduces to linear algebra over F₂.
- **[my inference] Still outstanding, and the one worth doing (5):** prove that every encoding of the depth-*n* triangle as a multilinear object either fixes the sign pattern (hence is equivalent to note 20's linear form and inherits its obstruction) or must range over all `2^{n(n+1)/2}` full-dimensional sign cones. The corpus's `every_sign_pattern_occurs` is most of the argument already; completing it would turn "no bridge found" into "no bridge of this shape exists", and it is Lean-expressible.
- **[my inference] Outstanding and cheap (6):** grep the full `openai/math` repository for "prime gap", "difference triangle", "Ducci", "Gilbreath", "Proth". Confirmed absence across 700+ results would settle the bibliographic question; I verified absence only across the `history.md` entries and two preprint pages.
- **[my inference] What would, conversely, count as evidence *for* a bridge** — so the conclusion is falsifiable: a theorem in the family whose hypothesis is about an *iterated* (composed) map rather than a tensor power; or a spectral-point functional shown to be monotone under composition with a non-monotone piecewise-linear map; or any statement in the family about `|x − y|` or about the asymptotics of signed binomial cancellation. None of these was found.

### Gaps

- The Medium article (403) might contain a technical dissection that would change the picture on the "wire/error ↔ height/period" claim; it is the one unread source with plausible relevance.
- No independent mathematical review of Theorem 1.1 exists as of 24 December 2026, so even the framework's own correctness is formally open.

---

## Summary table of candidate bridges

| # | Candidate | Gilbreath-side object | Non-linear? | Checkable? | Lean-expressible? | Verdict |
|---|---|---|---|---|---|---|
| 1 | Non-abelian / signed avatar | step on `ℕ → ℕ`, maps into non-abelian *G* | yes | yes | yes | **Best option; not killed by the avatar theorem (abelian hypothesis). Likely restates note 20; value is as a sharper negative.** |
| 2 | Mod-4 step law on entries | entries mod 4; `{0,d}` blocks | yes | yes | yes | **Corpus's own open item. Needs the sign bit; measurable now.** |
| 3 | 2-adic / ultrametric valuation | `v₂` of entries | yes (not a homomorphism) | yes | yes | Collapses onto parity: `|·|` is a 2-adic isometry. Same wall the Ducci *p*-adic note hits. |
| 4 | Subadditive / spectral functionals | row max, total variation | partly | yes | yes | Already in use as amplitude decay. Spectral points need restriction + tensor product; step is neither. |
| 5 | Tropical / max-plus rank | `max(x,y) − min(x,y)` | yes | yes | yes | Not tropically linear: degree-0 homogeneous and non-monotone (measured). No matrix, so no rank theory. |
| 6 | Circuit / communication bounds | `H_n : ℕ^{n+1} → ℕ` | n/a | n/a | n/a | Worst-case resource bound vs single-instance value claim. Fatal type mismatch; also kills the ATG route. |
| 7 | Tensor / border rank of abs-diff | the step as a bilinear form | no such object | n/a | n/a | `|x−y|` is not bilinear. Linearising fixes the signs, i.e. assumes the problem away. |
| 8 | Sandpile / nilpotent invariants | recurrent configurations | no (abelian) | yes | yes | Pre-empted by `cellwise_avatar_eq_parity`; no group action over ℕ anyway. |
