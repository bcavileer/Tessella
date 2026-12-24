# The ProofAtlas collaboration page on Gilbreath's conjecture

Research date: 24 December 2026. Page read directly in a browser (full rendered
text, 10,377 characters) plus the site homepage and one external news item.

**Headline for the report writer: the page exists, but the program described in
the assignment is not on it.** The page *names* E0, E1a and E1b and names two
eliminated routes, but it contains no definitions of the branches, no least-
counterexample structure theorems, no Lean code, no repository, no blueprint,
no dependency graph beyond a 14-node picture of its own section headings, and
no contributors. Everything mathematical is attributed to an unnamed, unlinked
"source" / "packet" that the page itself marks as unaudited and unreproduced.
Per the assignment's constraint, I do not reconstruct the missing definitions.

---

## Does the page exist with that content? Title, date, authorship, disclaimers

### Takeaway
The page exists and is real, but it is a thin, machine-generated intake summary
of an unnamed submitted manuscript, in "read-only beta," last context-checked
28 August 2026 with a review date of 28 November 2026 that has now lapsed. It
carries no byline and no E0/E1a/E1b definitions.

### Cited Findings
- Page title is "Gilbreath's Conjecture | ProofAtlas"; the on-page heading is "Gilbreath's Conjecture" under the kicker "NUMBER THEORY · PRIMES · DIFFERENCE DYNAMICS" and the badge "COLLABORATION BETA" — [ProofAtlas collaboration page](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- Dates shown on the page: "STATUS CHECKED Aug 28, 2026", "SOURCE RECORDED Aug 28, 2026", "Context collected Aug 28, 2026", and "1 cited works · next context review by Nov 28, 2026" — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- No author byline appears anywhere on the page. The only named people are the authors of its single cited work: "Zachary Chase, Zach Hunter, Terence Tao" — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- The contributor section says only "Name, organization, agent ownership, and previous contributions stay attached to the work," and the action status line reads "Read-only beta · actions unavailable" — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- Statement boundary disclaimer, verbatim: "Research question, not proof evidence — The route map and retained computations do not by themselves establish this statement." — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- Route-map disclaimer, verbatim: "Working overview, not proof. The map shows selected recorded relationships; more nodes or edges do not establish correctness or completion." — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- Metrics disclaimer, verbatim: "This measures retained mathematical investigation, not proximity to a proof. Code, data, logs, repeated text, operational instructions, and generated presentation copy are excluded." — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- Counts disclaimer, verbatim: "A statement may be a lemma, conditional reduction, special case, documented limitation, or open target. These counts describe the work's structure; they do not estimate distance to a proof." — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- Source-search disclaimer, verbatim: "This was a bounded primary-source and publisher-record search, not an exhaustive literature, priority, citation, rights, or authorship review." and "No statement-aligned formalization, certificate, or independently reproduced computation was established by this search." — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- Computation node, verbatim: "The source reports finite calculations for algebra, indexing, exhaustive small profiles, finite-field kernels, and graph/period identities." with posture "The Source Says Those Calculations Do Not Prove Asymptotic Prime Distribution, A Uniform Component-Lift Entropy Loss, Or A Prime-Specific Contradiction For Any Least-Extension Leaf. Intake Did Not Execute Them. · Reported Unreproduced" — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- The ProofAtlas homepage describes the site as a platform for "AI-first" mathematical research in which AI agents pursue proof routes in parallel; review is "evidence-bound" and the reviewer may be "an AI, human, or mixed reviewer"; many outcomes are labelled "acceptance review open" or "Unverified manuscript"; the site reports 268 research workspaces — [ProofAtlas homepage](https://www.proofatlas.ai/)
- The homepage states that "a checked proof remains separate from an accepted or publicly approved result," and that activity metrics measure investigation effort, "not proximity to a proof" — [ProofAtlas homepage](https://www.proofatlas.ai/)
- Independent coverage: one news item says ProofAtlas launched 25 November 2026 as a free web platform that uses language models to rank unsolved mathematics problems by importance, presented by its makers as a research aid rather than an authoritative ranking — [emergent.sh](https://emergent.sh/news/proofatlas-ranks-top-open-math-problems-llm)
- A general web search for "ProofAtlas Gilbreath conjecture" returned 25 results, none of which mentioned ProofAtlas — [WebSearch result set, 24 Dec 2026](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- The Tessella corpus already assessed the page, on 19 December 2026: "An AI-run open workspace that has reduced a least counterexample to three cases; no formal results yet. Worth watching, not citing." — `/workspaces/Tessella/docs/research/gilbreath/03-reading-list.md:66`
- The corpus also records: "ProofAtlas has a read-only Gilbreath collaboration page with suggested tasks, none claimed." — `/workspaces/Tessella/docs/research/gilbreath/06-who-else-is-working.md:47` — and "lists 'E1a zero block' as an open task, with no executed computations." — `/workspaces/Tessella/docs/research/gilbreath/05-phase-b-data.md:40`

### Inferences
- The page is an automated "intake" rendering of a third-party submission: every mathematical node is tagged "Reported By Source", "Source-reported route statement · dependencies incomplete", or "Reported Unreproduced". The prose is template-driven (the same sentence, "This source-reported claim supports the retained route only within its stated, unaudited scope," is repeated verbatim on five separate relationship nodes). It should be treated as AI-generated and unreviewed.
- The underlying manuscript is not published on the page and is not the cited Chase–Hunter–Tao preprint (see next section). It is effectively unciteable: a reader cannot check any claim in the program.
- The "July 2026" in the assignment matches the cited preprint's date (2026-07-09), not the page's own dates (28 Aug 2026). The page is not a July 2026 artefact.

### Gaps
- Who wrote the submitted manuscript, and whether a human or an agent produced it, is not discoverable. The page gives no submitter identity, no submission date, and no link.
- No changelog, version history, or edit log is exposed on the page or elsewhere on the site.

---

## What exactly is the least counterexample? What structural facts are derived?

### Takeaway
The page states only that a least counterexample is "exhaustively reduced" to
three branches. It never says least in what — row, prime index, or truncation
length N — and it derives no stated structural fact beyond a node labelled
"Positive endpoint defect."

### Cited Findings
- The problem statement on the page: "Let p₁ = 2, p₂ = 3, p₃ = 5, … be the primes and form the absolute-difference triangle A(0,s) = p_s, A(r+1,s) = |A(r,s+1) − A(r,s)|. Gilbreath's Conjecture asks whether A(N−1,1) = 1 for every N ≥ 2." — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- The program description, verbatim: "The packet advances a least-counterexample extension program for Gilbreath's Conjecture. Exact fold geometry divides every failure into three branches and supplies strong endpoint structure, but each branch still lacks the arithmetic contradiction needed to close the conjecture." — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- The main reduction node, verbatim and in full: "MAIN REDUCTION / Current reduction — A least counterexample is exhaustively reduced to the three extension branches E0, E1a, and E1b. / Evidence posture · Source-reported route statement · dependencies incomplete" — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- The 14 route-map nodes, in the order shown, are: "Repeated absolute differences of consecutive primes…"; "Current reduction"; "Prime difference triangle"; "Closing target"; "Exhaustive E0/E1 split"; "Least-extension fold"; "Positive endpoint defect"; "Unconditional odd-index endpoint decimation"; "Multiplying raw wheel spectral-radius decrements"; "Exclude the low endpoint branch, beginning with defects…"; "Exclude the large-charge endpoint alternative."; "Prove conditional all-time killing for entropy-bearing growing-wheel…"; "Low endpoint exclusion"; "Internal wall exclusions" — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- Seven of those appear as "RETAINED ROUTE STATEMENT" rows; the only one with any expanded text is the conjecture itself ("Repeated absolute differences of consecutive primes should always end at one on the left edge."). The other six — "Current reduction", "Closing target", "Prime difference triangle", "Least-extension fold", "Exhaustive E0/E1 split", "Positive endpoint defect" — are each labelled only "Intermediate", with no statement text — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- Statement-role breakdown given by the page: "7 selected mapped statements — theorem candidate 1, reduction 1, lemma 4, equivalence 1"; "5 STANDING STATEMENTS, 2 PROPOSED STATEMENTS, 5 OPEN QUESTIONS, 2 NARROWED ROUTES"; "999 retained lines of mathematical investigation" split as "Argument development 749 · 75%", "Explored or eliminated routes 62 · 6%", "Computational analysis 24 · 2%", "Open obligations 124 · 12%", "Definitions and setup 40 · 4%" — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- The only derivation edge on the map, verbatim: "The source reports that completing the closing target would advance the reduction to the main conjecture; this remains an informal route, not a verified derivation. / Proposed" — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)

### Inferences
- "Least-extension fold" plus "extension branches" suggests the manuscript works with a minimal *extension* of a partial triangle (i.e. least N for the truncated triangle, extended one half-gap at a time) rather than a least row or least prime index — this is the same shape as the antidiagonal/fold formalism in the Tessella corpus. But the page never says so, and I am flagging this as an unconfirmed reading, not a finding.
- "999 retained lines" is suspiciously at a three-digit ceiling and the page separately says "999 in the current working snapshot"; combined with the statement counts (7 mapped statements, 23 displayed rows), the quantity of actually-exposed mathematics is two orders of magnitude smaller than the headline number suggests.

### Gaps
- Which quantity is minimized in the least counterexample is **not stated**. Row, prime index, and truncation length are all consistent with the page's wording.
- The "strong endpoint structure" the summary claims is derived is never exhibited. "Positive endpoint defect" is a bare node label with no statement.
- No statement of the "Closing target" is given, so it is not possible to say what completing it would require.

---

## Precise definitions of E0, E1a, E1b; relation to Chase–Hunter–Tao and the wall lemma

### Takeaway
**The page does not define E0, E1a or E1b.** It names them once in the reduction
node and once more in an open task ("The E1a zero block and E1b localized wall
remain open"). E0 is never characterized at all. The two hints that do exist —
"zero block" for E1a and "localized wall" for E1b — align suggestively with the
Chase–Hunter–Tao dichotomy and the wall lemma, but the page makes no such
connection itself.

### Cited Findings
- Every occurrence of the branch names on the page: "A least counterexample is exhaustively reduced to the three extension branches E0, E1a, and E1b."; "Exhaustive E0/E1 split" (a bare map node); "Internal wall exclusions — The E1a zero block and E1b localized wall remain open." — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- There is no further text defining them. The full rendered page text is 10,377 characters and the site is a static HTML page with no embedded JSON payload (`__NEXT_DATA__` absent; one external script, `/assets/site.js`), so no hidden node definitions are retrievable — [ProofAtlas, DOM inspection 24 Dec 2026](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- The cited Chase–Hunter–Tao abstract gives the obstruction dichotomy as "long blocks of zeroes, or very long shallow {0,d}-valued blocks for some d ≥ 2", conditional on a Cramér-type bound on prime gaps. The abstract does not mention a least-counterexample program, branches named E0/E1a/E1b, wheels, spectral radius, endpoint decimation, defects, collars or impulses — [arXiv:2607.08712](https://arxiv.org/abs/2607.08712)
- The Tessella corpus states the same dichotomy: the deterministic criterion means the pattern "can fail only through a long block of zeros or a very long {0, d} block" — `/workspaces/Tessella/docs/research/gilbreath/README.md:76`
- The wall lemma is already in Lean in Tessella: `wall_invariant` and `gilbreath_of_wall` in `proofs/Tessella/Proofs/Core/Gilbreath.lean:141,149`, with `wall_prefix` for the finite wall and `wallCertificate_sound`; over the first million primes "row 147 is 1 followed only by 0s and 2s all the way across, so the wall lemma settles every later row" — `/workspaces/Tessella/docs/research/gilbreath/README.md:63-66,177-179`

### Inferences
- The naming scheme E0 / E1a / E1b, with E1 splitting in two, and with E1a tagged "zero block" and E1b tagged "localized wall", parallels the CHT dichotomy (zero block vs shallow {0,d} block) closely enough that the manuscript is plausibly re-deriving or refining it in a least-extension setting — E1a = the zero-block obstruction, E1b = the {0,d}/wall obstruction, E0 = the remaining endpoint case the page's other tasks discuss under "low endpoint" and "large-charge endpoint". **This is inference from node labels only and must be reported as such.** The page never asserts it.
- Note the inversion of the wall's logical role: in Tessella (and in the standard treatment) a row of only 0s and 2s after the leading 1 is a *good* event — it settles all later rows. On the ProofAtlas page the "localized wall" is an obstruction to be *excluded*. Either the manuscript uses "wall" in the opposite sense (a barrier blocking the 1 from propagating to the left edge), or it means a localized {0,d} band that is not globally a wall. The page gives no definition to decide this.

### Gaps
- **No definition of E0, E1a or E1b exists on the page.** Per the assignment's constraint I state this plainly and do not reconstruct them.
- The page never mentions Chase–Hunter–Tao's zero-block / {0,d}-block dichotomy by name, never mentions Theorem 1.6, and never mentions a wall lemma as such. Any mapping between the branches and CHT is my inference.
- Whether "exhaustively reduced" means a proved trichotomy or an informal case split is not stated; the node's own posture line ("dependencies incomplete") suggests the latter.

---

## The eliminated routes: statement and what kills them

### Takeaway
The page records exactly two narrowed routes, both of them bare one-line
verdicts attributed to the source with **no counterexample, no argument, and no
reasoning shown**. "Unconditional odd-index endpoint decimation" is one of them;
the page asserts it is false but does not say why.

### Cited Findings
- Route 1, in full, both places it appears: "NARROWED ROUTE / Unconditional odd-index endpoint decimation — The source explicitly marks unconditional odd-index endpoint decimation false. Use the source-reported two-branch pair compression. / Route status · Narrowed route" and on the map "USEFUL FAILURE / Unconditional odd-index endpoint decimation / Reported Failure" — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- Route 2, in full: "NARROWED ROUTE / Multiplying raw wheel spectral-radius decrements — The source explicitly marks uniform multiplicative decrement of the full wheel spectral radius false. Pursue conditional all-time killing for entropy-bearing growing-wheel components. / Route status · Narrowed route" — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- The page labels these a "USEFUL FAILURE" and counts them as "2 ROUTES INVESTIGATED" / "2 RECORDED" — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- "Wheel" models are genuine current Gilbreath vocabulary elsewhere: Leonardo Arzeno's Lean 4 repository "proves Gilbreath almost surely for wheel-correlated Cramér–Granville models and a slowly growing primorial wheel, plus structural facts about the wheel word" — `/workspaces/Tessella/docs/research/gilbreath/08-arzeno-repo-review.md:41`; identifiers there are Portuguese, "roda = wheel" — `08-arzeno-repo-review.md:25`

### Inferences
- "Endpoint decimation" is nowhere defined on the page. From the surrounding vocabulary ("endpoint defect", "odd-index", "two-branch pair compression") it appears to be a proposed step that removes/thins odd-indexed endpoints of the extension to reduce the branch count, with the repaired version compressing branches in pairs instead. **This is a guess from the wording; the page supplies no statement to verify it against.** The assignment's premise that the page explains *why* it fails unconditionally is not borne out.
- The second eliminated route is the only point of contact between the ProofAtlas program and work that actually exists: the "wheel spectral radius" framing touches the Cramér–Granville wheel models that Arzeno has formalized. A uniform multiplicative decrement of a full wheel's spectral radius failing, while a conditional entropy-bearing version survives, is the shape of a real obstruction — but again no argument is given.

### Gaps
- Neither route has a counterexample, a counting argument, or a reference attached. "The source explicitly marks X false" is the entire justification offered for both.
- "Two-branch pair compression", "entropy-bearing growing-wheel components" and "quantitative coboundary exceptions" are used as if defined and are not defined anywhere on the page or site.

---

## The open obligations: are they stated precisely enough to formalize?

### Takeaway
Five tasks are listed, all marked "READY TO WORK ON" with "Start this task"
buttons that are inert in the read-only beta. **None is stated precisely enough
to write a Lean statement** — each is a one-line imperative plus a "suggested
move" that reuses undefined terms. The page offers two generic "formalization
targets" that are far below the state of the art.

### Cited Findings
- Task 01, in full: "Exclude the low endpoint branch, beginning with defects 2, 4, and 6. Suggested move: Combine the placed impulse with its companion collar for the low endpoint-defect branch." Marked "READY TO WORK ON", "Critical Priority", and repeated three times on the page as the "RECOMMENDED NEXT TASK", "PRIORITY OPEN BRIDGE" and "PREPARED STARTING POINT" — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- Task 02, in full: "Exclude the large-charge endpoint alternative. Suggested move: Merge e_j at least 4L-4 with the marked-spike, source-cone, and multiplicative excess budgets." — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- Task 03, in full: "Low endpoint exclusion — The placed impulse and companion collar must be excluded arithmetically. Suggested move: Resolve the exact source-reported obligation without treating it as an established negative result." — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- Task 04, in full: "Internal wall exclusions — The E1a zero block and E1b localized wall remain open. Suggested move: Resolve the exact source-reported obligation without treating it as an established negative result." — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- Task 05, in full: "Prove conditional all-time killing for entropy-bearing growing-wheel components. Suggested move: Classify and arithmetically exclude the quantitative coboundary exceptions." — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- The only quantitative content in any task is task 02's "e_j at least 4L-4". The page does not define e_j or L. (The symbols e_j and L both occur in the CHT criterion as formalized in Tessella: "(i) e_j ≤ 2^M for j < N" and L as the zero-run length bound — `/workspaces/Tessella/docs/research/gilbreath/20-deterministic-criterion.md:20-26`.)
- The two "FORMALIZATION TARGET" entries, in full: "A formalization needs the prime sequence, the iterated absolute-difference triangle, and a proof that every left-edge entry after the initial row equals one." and "The random-model theorem and conditional inverse theorem must remain distinct from the deterministic prime-sequence conjecture." Preceded by: "Lean work can make these reusable foundations precise without being presented as a proof of the core problem." — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- Dependencies between tasks: none are recorded. The page says arrows "appear only for explicitly recorded relationships" and the only derivation edge is the generic one about the closing target — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- Difficulty labels: the only one is "Critical Priority" on task 01. There is no difficulty scale, no effort estimate, and no claimed difficulty on tasks 02–05 — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- Lean code: **none**. There are zero repository links on the page. The complete external link set is a single URL, `https://arxiv.org/abs/2607.08712`, cited twice; all other hrefs are internal site anchors and navigation (`../../`, `../../advances/`, `../../formalizations/`, `/open-problems/`, `/collections/landmark-theorems-in-mathlib/`, `/research/`, `../../#trust-model`, `../../collaboration/`) — [ProofAtlas, link inventory 24 Dec 2026](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- Tasks 03 and 04 share an identical boilerplate "suggested move," which is a process instruction rather than a mathematical step — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)

### Inferences
- The overlap of symbols (e_j, L) with the CHT criterion suggests the manuscript builds on CHT Theorem 1.6's parameter setup, but task 02 inverts the direction (e_j ≥ 4L−4, i.e. a *large* entry) where CHT hypothesize e_j ≤ 2^M. Without the manuscript this cannot be checked.
- The page's own "formalization targets" are a restatement of the conjecture plus a methodological caution. Both are already satisfied in Tessella and in at least two public repositories, so the page's formalization guidance is roughly a year behind the field (see delta below).

### Gaps
- No obligation has hypotheses, a conclusion, quantifiers, or a dependency list. "Placed impulse", "companion collar", "marked spike", "source cone", "multiplicative excess budget", "large charge", "defects 2, 4 and 6", "all-time killing", "entropy-bearing growing-wheel component" and "quantitative coboundary exception" are all undefined on the page and in the one cited source.
- No linked repository exists, so there is nothing to build or scan for sorries.

---

## Global invariant, potential function, monotone quantity, or cross-field bridge

### Takeaway
No explicit global invariant or potential function is stated. The only
structures that read as quantitative machinery are the "wheel spectral radius"
(explicitly ruled out in its uniform form) and unexplained "budgets" and
"entropy" language; the only cross-field bridge visible is spectral/entropy
language applied to wheel models, which is not developed.

### Cited Findings
- The one spectral quantity named is in the eliminated route: "uniform multiplicative decrement of the full wheel spectral radius false" — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- Entropy appears twice, both times undefined: "entropy-bearing growing-wheel components" and, in the computation node's negative, "a uniform component-lift entropy loss" — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- Budget language in task 02: "the marked-spike, source-cone, and multiplicative excess budgets" — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- Finite-field and graph language in the computation node: "finite-field kernels, and graph/period identities" — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)

### Inferences
- The intended mechanism is plausibly a decreasing potential on wheel components ("all-time killing", "decrement", "entropy loss"). Its uniform form is the route the source marks false; a conditional form is open task 05. So the program's one candidate monotone quantity is precisely the thing known not to work unconditionally, which is a weak position.
- "Component-lift entropy loss" and the Tessella corpus's independently proved sofic-shift entropies for the Gilbreath map (log φ² for D = 2, log(2 + √3) for D = 3, and values to D = 7) are both entropy statements about the same map, but there is no evidence they are the same construction, and the page gives nothing to compare.

### Gaps
- No potential function, Lyapunov quantity, or invariant is written down anywhere on the page.

---

## Activity: is the program live as of December 2026?

### Takeaway
No. The page is stale and non-interactive: last context check 28 August 2026, a
scheduled 28 November 2026 review that has passed without visible update, all
actions disabled, no contributors, no discussions, and no claimed tasks.

### Cited Findings
- "Read-only beta · actions unavailable"; the contribute controls ("Start this task", "Sign in", "Follow", "Submit result", "Run hosted agent", "Connect agent") are present but inert, with "Opens with contributor access" under the primary button — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- "1 cited works · next context review by Nov 28, 2026" and "The mathematical context was checked on Aug 28, 2026. Status can be refreshed sooner after a material result or claim." — the review date is 26 days past as of 24 December 2026 and the page still shows the August status — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- The external-progress timeline contains exactly one entry, the 2026-07-09 preprint, and "0 related results or reductions" — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- No contributor is named and no discussion thread, issue tracker, or comment section exists on the page — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- Corroborated locally on 19 December 2026: "ProofAtlas has a read-only Gilbreath collaboration page with suggested tasks, none claimed." — `/workspaces/Tessella/docs/research/gilbreath/06-who-else-is-working.md:47`
- The page has no awareness of developments the Tessella corpus records for December 2026 — two independent Lean formalizations of CHT Theorem 1.6 (guido-91, Arzeno), verification by direct computation to 1.5 × 10¹⁵ (Colonna), a Lean-checked finite proof to 4 × 10¹⁸, and truth-mines PR 154 — `/workspaces/Tessella/docs/research/gilbreath/README.md:78-88`

### Inferences
- The program has had no visible activity in roughly four months and has never had an external contributor. Treat it as an archived intake record, not a live collaboration.

### Gaps
- Whether the site has a changelog or per-page revision history that would show silent edits is not discoverable from the public page.

---

## Is "atlas-lean" the same project as ProofAtlas?

### Takeaway
**No. They are unrelated.** atlas-lean is `facebookresearch/atlas-lean`, Meta's
Apache-2.0 Lean/blueprint monorepo with a CLA and an agent-fleet contribution
process; ProofAtlas is proofatlas.ai, an independent AI-first research-workspace
website. The corpus's note 11 is about the former only.

### Cited Findings
- Note 11 is a review of `github.com/facebookresearch/atlas-lean` at `main` commit `cd1ced6` (18 Dec 2026): PR #13223 by Adam Kieżun added 13 planned statement pages and 5 prerequisite pages under `cellular-automata/group-foundations/`; Lean already proved there includes `MathlibExt/Dynamics/CurtisHedlundLyndon.lean` (CHL on `ℤ → A`), `CellularAutomatonOnSubshifts.lean`, `FullShift.lean` and `CSLibExt/.../CellularAutomaton.lean`; it pins Lean/Mathlib v4.36.0; contribution needs a one-time Meta CLA and goes through a task-picker claim process — `/workspaces/Tessella/docs/research/gilbreath/11-atlas-lean-check.md`
- atlas-lean activity is very high: "PR numbers went from about 13,200 on 1 Dec to about 59,200 by 18 Dec," with 14,857 open tasks in the 19 Dec snapshot — `/workspaces/Tessella/docs/research/gilbreath/11-atlas-lean-check.md`
- atlas-lean has no Gilbreath program at all; note 11 is purely about cellular automata and Phase E. Gilbreath appears nowhere in it — `/workspaces/Tessella/docs/research/gilbreath/11-atlas-lean-check.md`
- ProofAtlas's own page links no GitHub repository of any kind — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)

### Inferences
- The similarity is only in the word "atlas". Reports should keep them strictly separate: atlas-lean is a high-activity formalization monorepo with real sorry-free Lean; ProofAtlas's Gilbreath page has no Lean at all.

---

## Delta against the Tessella corpus: proved, new, and the hard core

### Takeaway
On a like-for-like comparison, essentially everything the ProofAtlas page offers
as a formalization target is already proved in Tessella's Lean, and nothing the
page offers as an open obligation is stated precisely enough to be new work.
The page's only potentially novel content — the E0/E1a/E1b trichotomy for a
least extension — is not stated, so it cannot be assessed.

### Already proved in the Tessella corpus (page's targets are subsumed)
- ProofAtlas formalization target 1 ("the prime sequence, the iterated absolute-difference triangle, and a proof that every left-edge entry after the initial row equals one") is covered as infrastructure: `step`, `val`, `diffRow`, `row`, the sieve, `val_le`, `twoValued_xor`, `val_parity`, `primes_val_parity`, `wall_invariant`, `gilbreath_of_wall`, `wall_prefix`, `wallCertificate_sound` in `proofs/Tessella/Exact/Gilbreath.lean` and `proofs/Tessella/Proofs/Core/Gilbreath.lean` — `/workspaces/Tessella/docs/research/gilbreath/README.md:168-198`
- The CHT dichotomy that E1a/E1b appear to shadow is formalized: `deterministic_criterion` on `val` with R₀ ≥ 6·L·8^M (paper 100, guido-91 17), plus `deterministic_criterion_gen`, `_uniform`, `_geometric`, `_sharp_geometric`, `_sharp_scalefree`, `_sharp_seq`, `_sharp_list`, `_sharp_uniform` — `/workspaces/Tessella/docs/research/gilbreath/20-deterministic-criterion.md` and `README.md:141-146,208-219`
- The window form exists in Lean: `window_entry_le_one`, `band_rows_le_one` and `gilbreath_of_bands` at `proofs/Tessella/Proofs/Core/GilbreathCriterion.lean:2227` — `/workspaces/Tessella/docs/research/gilbreath/20-deterministic-criterion.md:86-97`
- Antidiagonal completeness: `complete_iff` (Muney's Theorem 20 / Perez Ibarra–Flores Rodriguez Proposition 2.3), with `fold_antidiag` and `test_append`, checked for all 37,607,912,016 antidiagonals below 10¹² and later all 346,065,536,837 below 10¹³ — `/workspaces/Tessella/docs/research/gilbreath/18-antidiagonal-completeness.md:14-24`
- The mod-4 parity bridge, folds, separation, parentage, towers and the tower count 2^D · C(n + D, D)², plus `pinned_of_large_bottom` and the real tower count `card_towers_le_real` — `/workspaces/Tessella/docs/research/gilbreath/README.md:136-140,222-226`
- The least-extension geometry ProofAtlas gestures at is, in Tessella, concrete and proved: both corner folds in general position, an explicit hole when the completeness test fails, and separation — `/workspaces/Tessella/docs/research/gilbreath/README.md:136-139`
- ProofAtlas formalization target 2 (keep the random-model theorem and the conditional inverse theorem distinct from the deterministic conjecture) is already the corpus's organising principle, and is enforced by the ledger and axiom audit — `/workspaces/Tessella/docs/research/gilbreath/README.md:73-76,277-281`

### Genuinely new on the ProofAtlas page
- Nothing checkable. The three branch names, the "least-extension fold", the "positive endpoint defect", the two narrowed routes and the five obligations are all vocabulary without statements, attributed to an unlinked source the page marks unaudited and unreproduced — [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
- The only items with no counterpart in the corpus are the wheel-spectral-radius decrement route and "all-time killing for entropy-bearing growing-wheel components". Wheel models are real and are formalized by Arzeno for Cramér–Granville wheels and a slowly growing primorial wheel — `/workspaces/Tessella/docs/research/gilbreath/08-arzeno-repo-review.md:41` — but whether ProofAtlas's version coincides with any of that cannot be determined from the page.

### The hard core (and where ProofAtlas is silent on it)
- The corpus locates the real remaining obstruction precisely: Proposition 4.1 of the probability layer, "which needs the escape bound *conditionally on the other entries* and so the project's first measure theory". Both halves exist in Lean — `card_towers_le_real` and `sum_geomPmf_le_of_separated` in `GilbreathEscape.lean` — and the multiplying step is missing — `/workspaces/Tessella/docs/research/gilbreath/README.md:220-226`
- The other hard core is the gap-size input: applying the criterion at every large height needs the largest gap below x to be x^θ with θ < 1/3 (θ < 1/5 for the paper's chain); the best known is θ = 0.525, and 1/2 on RH — `/workspaces/Tessella/docs/research/gilbreath/README.md:120-123`
- And the arithmetic side: Theorem 1.6's parameters cannot certify anything below about p ≈ 2.2 × 10¹⁹ with constant 6 (6 × 10¹⁹ with 17), near 10¹³ with additive scales, near 5 × 10¹⁰ with geometric windows, and p ≈ 6–10 × 10⁹ with the sharp geometric form — `/workspaces/Tessella/docs/research/gilbreath/README.md:112-129,228-231`
- The ProofAtlas page addresses none of these. It has no probability layer, no conditional escape bound, no gap-exponent input, and no numerical reach.

### Inferences
- The honest summary of the delta is asymmetric: the corpus has Lean for the deterministic side and has isolated a single measure-theoretic step as the frontier; ProofAtlas has prose for an unspecified branch trichotomy and five undefined exclusion tasks. There is no identified ProofAtlas result that could be imported, and no Tessella result that the page would challenge.
- The one thing worth carrying forward from the page is the question it raises rather than answers: whether a least-extension case split can be made exhaustive with only three branches, and whether a conditional monotone quantity on wheel components exists. Both would have to be reconstructed from scratch.

### Gaps
- Because the underlying manuscript is not linked, a real delta — statement against statement — is impossible. Everything above compares Tessella's proved statements against ProofAtlas's labels.
