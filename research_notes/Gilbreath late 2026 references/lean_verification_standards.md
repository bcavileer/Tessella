# Late-2026 standards for trusting a large AI-assisted Lean 4 proof (Alpöge/RH verification), and a checklist for the Tessella Gilbreath modules

Research date: 24 December 2026. Local toolchain checks run against
`/workspaces/Tessella/proofs` (Lean `v4.37.0-rc2`).

A note on the brief: the assignment described `lake comparator` and `con-leche --compare`
as things to confirm. Both are real and both were confirmed. Two details in the brief
did **not** survive checking and are corrected below: the independent-kernel set is not
"nanoda, lean4lean, others" assembled ad hoc (five checkers now ship **inside the Lean
toolchain**), and the reported line counts are right in magnitude but the precise figures
differ from the round numbers (see Q4).

---

## Q1. Do the four URLs exist and say what was described?

### Takeaway
All four exist and broadly say what was described, but the Lean community blog post is far
[CORRECTION 24 Dec 2026: this undersells it. The four criteria are a protocol, each naming its
tooling, and the post's load-bearing technical fact was missed here — `con-leche` and `con-ron`
"come with a formal proof, relative to set theory, that they cannot accept a false proof". The
brief's description was accurate.] The original reading follows: thinner than the brief implies — it names the tools and gives four criteria, and nothing
more. The operational detail lives on Andrew Sutherland's and Michael Rubinstein's audit
pages, which are the primary sources worth reading.

### Cited Findings
- "Lean verification of the Riemann Hypothesis", dated 2026-11-21 13:55, authored as a joint
  statement by the Lean FRO and the Mathlib Initiative — [Lean community blog](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)
- The post states four criteria, in these words: (1) "The statement of the Riemann Hypothesis
  is correct" — it "is part of Mathlib" and "has been carefully vetted by experts in Lean and
  number theory"; (2) "Alpöge's library compiles correctly"; (3) "The code proves the correct
  statement" — the community "has added a file that isolates the statement of the Riemann
  Hypothesis and imports only Mathlib"; (4) "The Lean proof is valid" — "The exported raw
  proof has been checked by several proof checkers." — [Lean community blog](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)
- The post names `comparator` and `con-leche --compare`, "both confirming that the theorem
  proved in Alpöge's library is exactly Mathlib's statement". It names Lean's official kernel,
  `con-leche` and `con-ron`, and says the latter two "come with a formal proof, relative to set
  theory, that they cannot accept a false proof." It does **not** use the phrase "lake
  comparator", does not name nanoda or lean4lean, gives no timings, and has no limitations
  section. — [Lean community blog](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)
- The post says the checks "ran on an inert export of the proof, out of reach of hypothetical
  malicious code in the Lean proof sources." The term "kernel replay" does not appear on it. — [Lean community blog](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)
- "Alpöge/Claude proof of the Generalized Riemann Hypothesis", maintained by Michael Rubinstein
  (Waterloo). No single publication date; it records 20 Nov 2026 (announcement), 25 Nov 2026
  (shortened proof), Lean checks dated 21 and 26 Nov 2026, most recent revisions 11 Dec 2026.
  It links Alpöge's announcement (alpo.ge/remark.pdf), the shortened proof
  (github.com/lsernau/grh-lean), two expository papers, and independent checks by Rubinstein,
  Andrew Sutherland (MIT), Elliot Arledge and Bartosz Naskręcki. — [Rubinstein index](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/)
- Wikipedia, "Alpöge's proof of the Riemann hypothesis", exists. It states Alpöge released a
  Lean proof of RH and GRH for Dirichlet L-functions on 20 November 2026, developed with an
  internal version of Claude at Anthropic; that the Lean FRO and Mathlib Initiative stated full
  confidence on 21 November; that the original formalization was about 17 million lines; and
  that Anthropic researcher Luke Sernau released shorter versions on 25 November, one about
  300,000 lines and one about 76,000. — [Wikipedia](https://en.wikipedia.org/wiki/Alp%C3%B6ge%27s_proof_of_the_Riemann_hypothesis)
- "Formal Papers — Lean 4 Formalizations of Research Mathematics" (Google DeepMind) exists,
  with sections Overview, Atlas, Catalog, PaperLib, Megatheorems, References, Contribute. — [Formal Papers](https://google-deepmind.github.io/formal-papers/)

### Inferences
- The blog post is a *statement of confidence*, not a protocol document. Anyone copying "the
  late-2026 standard" should copy Sutherland's and Rubinstein's pages, not the blog post.

### Gaps
- The blog post's full verbatim text was not retrievable; the fetch tool summarized and quoted
  the criteria but declined to reproduce the whole page.

---

## Q2. Is `lake comparator` a real Lake subcommand? What are its inputs, sandboxing and guarantees? Same for `con-leche`.

### Takeaway
`lake comparator` is a real, first-class Lake subcommand — Comparator began as the separate
`leanprover/comparator` project, was **merged into Lean core in v4.35.0**, and the standalone
repo is deprecated. It is present and working in the Tessella toolchain. `con-leche` is a
separate verified kernel (`leanprover/con-leche`) whose binary now also **ships inside the Lean
toolchain**. A second subcommand, **`lake check`**, is the one actually relevant to Tessella:
it is "comparator without a challenge" — whole-project export, sandboxed, replayed through
every bundled checker, with axiom enforcement.

### Cited Findings
- Comparator is "a trustworthy judge for Lean proofs", originally developed by the Lean FRO with
  feedback from the AIMO team for AIMO competitions and trustworthy LLM Lean evaluation on
  Kaggle. The repo is **deprecated as a standalone project**: "It was merged into Lean core in
  v4.35.0 as `lake comparator` and `lake check`, which … are the only versions that will receive
  security and performance improvements." — [comparator README](https://raw.githubusercontent.com/leanprover/comparator/master/README.md)
- Standalone prerequisites were `landrun` (sandbox), `lean4export` matching the project's Lean
  version, and optionally `nanoda`, overridable via `COMPARATOR_LANDRUN`,
  `COMPARATOR_LEAN4EXPORT`, `COMPARATOR_NANODA`. — [comparator README](https://raw.githubusercontent.com/leanprover/comparator/master/README.md)
- **Verified locally** (`lake comparator --help`, Lake 5.0.0-src+97c12b4 / Lean 4.37.0-rc2): usage
  is `lake comparator [--config <FILE>] [--challenge-from-export <FILE>] [--solution-from-export
  <FILE>] [--paranoid] [--inadvisably-no-sandbox] [--json]`. It "Establishes that every named
  theorem in a solution Lean file proves the same statement as in a challenge Lean file, uses no
  axiom outside the permitted list, and is accepted by the kernel." The in-core version uses
  **bubblewrap (`bwrap`)**, not landrun: requirement 4 reads "You have `bubblewrap` installed for
  sandboxing the, potentially dangerous, build of the solution. `bubblewrap` is currently only
  available on Linux systems so comparator can only be safely used on Linux."
- The in-core help states the central caveat verbatim: "comparator has no way to figure out
  whether the statements in the challenge file properly correspond to the meaning intended by
  their author. It can only establish that the statements as written down are correct with a
  very high degree of certainty." Its seven listed assumptions are: everything transitively
  imported by the challenge is trusted; `lakefile.toml`/`lakefile.lean` and `lake-manifest.json`
  and their dependencies are trusted; a clean build with no pre-existing `.lake`; bubblewrap
  installed; not run as a privileged user; the Lean kernel (or with `--paranoid` at least one of
  the kernels) is sound; and the solution does not exploit other software or hardware. — verified locally
- `comparator.json` schema, verified locally from `lake comparator --help`:
  ```json
  {
    "challenge_module": "Challenge",
    "solution_module": "Solution",
    "theorem_names": ["imo2024_p1"],
    "definition_names": [],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    "external_kernels": {"nanoda": ["nanoda_bin"]}
  }
  ```
  `challenge_module`, `solution_module`, `theorem_names` and `permitted_axioms` are required.
  The help notes: "`permitted_axioms` is deliberately not defaulted: it is what the verdict
  means, so the challenge author states it."
- `--paranoid` is documented locally as: "also run all external checkers bundled with Lean
  besides Lean's own kernel: `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche` and
  `con-ron`." — verified locally
- Comparator's **known gameability**: "Definition holes are gameable. A solution can define a
  `Prop` hole to be the conjecture itself." These "must always be checked with an additional
  (potentially human) verifier." — [comparator README](https://raw.githubusercontent.com/leanprover/comparator/master/README.md)
- `lake check` (verified locally, `lake check --help`): "Builds the default build targets,
  exports them, and replays the result through the kernel, erroring on any use of non-standard
  axioms. The project is untrusted input: its configuration is evaluated, and its code built and
  exported, inside a `bwrap` sandbox, and none of its `.olean` files is ever loaded into Lake's
  own address space." It requires a `lake-manifest.json` and default targets. Exit codes: 0 all
  checkers accept and only permitted axioms used; 1 rejection / disallowed axiom / build failure;
  2 could not start (missing `bwrap`, no manifest, no default targets). `--from-export=<file>`
  takes "an NDJSON export as generated by `leanexport`".
- `con-leche` is "a checker for Lean developments … written in Lean"; the OVERVIEW is described
  in-repo as "a guided tour of the verification, written by an AI agent (Claude) working with
  the maintainer." Inputs: a `lean4export` NDJSON file, or compiled `.olean` modules via
  `--olean` with `--search-path`. — [con-leche OVERVIEW](https://raw.githubusercontent.com/leanprover/con-leche/master/OVERVIEW.md)
- con-leche modes: `--verified` (default; "the only mode the soundness theorem covers"),
  `--trusted` (faster, not covered by the theorem, for debugging), **`--compare CHALLENGE
  SOLUTION`** — "checks a challenge that may contain holes (axioms or `sorry`) and a solution
  that fills them. A hole is accepted if the solution has a constant with the same name and
  type" — and modular modes (`--check-graph`, `--olean --module`, `--olean --modular`,
  `--olean --schedule`). Exit codes: 0 accepted, 1 rejected, 2 declined (unsupported feature),
  3 error. — [con-leche OVERVIEW](https://raw.githubusercontent.com/leanprover/con-leche/master/OVERVIEW.md)
- con-leche's guarantee: "an accepted input has a model in any model of the `SetTheory`
  interface… Consistency corollary: an accepted lean4export file cannot contain a theorem of
  type `False`," relative to a `SetTheory` instance existing. Its own proofs use only `propext`,
  `Classical.choice`, `Quot.sound`. — [con-leche OVERVIEW](https://raw.githubusercontent.com/leanprover/con-leche/master/OVERVIEW.md)
- con-leche limitations: the theorems do not cover `--trusted`, the scheduler's own result, or
  other flags; the `.olean` reader is "tested against Lean's loader on `Init`, not proved
  correct"; it reads `.olean` format versions 2, 4 and 5 and declines others; it differs from the
  official kernel in some accept/reject cases; "Ordinary checking declines non-standard axioms
  and `native_decide`/`bv_decide` proofs"; "Declarations that use `sorryAx` are declined."
  Each worker thread reserves ~1 GiB of address space. — [con-leche OVERVIEW](https://raw.githubusercontent.com/leanprover/con-leche/master/OVERVIEW.md)
- As used on the RH proof, con-leche was run as:
  ```
  git clone https://github.com/leanprover/con-leche && cd con-leche
  git checkout compare
  lake build con-leche
  .lake/build/bin/con-leche --compare challenge.ndjson solution.ndjson
  ```
  — [Sutherland, RH verification files](https://math.mit.edu/~drew/grh/)
- Lean's own reference manual for **4.37.0-rc2** documents comparator: "Run `lake comparator
  --paranoid`, which checks with several independent kernels. A positive result means the
  statements match exactly, the proofs pass all configured kernels, and only permitted axioms are
  used. Proofs are built in a sandbox and exported for validation outside it. Remaining
  assumptions include the soundness of Lean's logic, the correctness of the comparator plumbing
  and sandbox, and the absence of human error in the challenge statement." — [Lean Language Reference 4.37.0-rc2, Validating Proofs](https://lean-lang.org/doc/reference/4.37.0-rc2/ValidatingProofs/)
- A Zulip thread records a real failure mode: running comparator with both files in one project
  gave "unknown target `Challenge`"; Henrik Böving's reply shows the lakefile needs both
  `Solution` and `Challenge` declared as `lean_lib` targets. — [Zulip: "Does anyone use Comparator?"](https://leanprover-community.github.io/archive/stream/113488-general/topic/Does.20anyone.20use.20Comparator.3F.html)
- Comparator is listed on Reservoir as `@leanprover/Comparator`. — [Reservoir](https://reservoir.lean-lang.org/@leanprover/Comparator)

### Inferences
- For Tessella, `lake check --paranoid` is the right tool and `lake comparator` is the wrong
  one by default. Comparator answers "did an untrusted third party fill my hole?"; Tessella owns
  both sides. `lake check` answers "does my whole project export, replay through five
  independent kernels, and use only standard axioms?" — which is exactly the superset of what
  `check_headline_axioms` does today.
- The comparator "definition holes are gameable" warning is the direct formal analogue of the
  note-12 problem: a hole the solver gets to define, or a structure field the author gets to
  assume, is outside the verdict's scope. The documented remedy is identical — an additional,
  possibly human, verifier.

### Gaps
- The Lean community blog's phrasing "`con-leche --compare`" against Sutherland's "`lake
  comparator`" is a naming inconsistency between sources rather than a contradiction: they are
  two different tools, both run. The brief's phrase "lake comparator" is correct for the Lake
  subcommand; the blog never writes it that way.

---

## Q3. Which independent type-checkers exist, which were run, how long, and their limits?

### Takeaway
Five independent checkers now ship **bundled with the Lean toolchain** (`leanchecker-paranoid`,
`lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`), plus `leanchecker` for `.olean` replay and
`leanexport` for NDJSON export. I confirmed all seven binaries are present in the Tessella
toolchain at `v4.37.0-rc2`. "Kernel replay" means re-running the kernel over stored declarations
rather than re-elaborating source — for `.olean` files via `replayFromImports`, or over an
export file.

### Cited Findings
- **Verified locally.** `/home/node/.elan/toolchains/leanprover--lean4---v4.37.0-rc2/bin`
  contains: `con-leche`, `con-ron`, `lean4lean`, `nanoda_bin`, `leanchecker`,
  `leanchecker-paranoid`, `leanexport` (and `cadical`, `leanir`, `leantar`). The same set is
  present in the co-installed `v4.35.0` toolchain. `bwrap` is at `/usr/bin/bwrap`. None of these
  checkers is on `PATH` by default — only the elan shims in `/home/node/.elan/bin` are, which
  carry `lean`, `lake`, `leanchecker`, `leanc` but not the checkers.
- Lean's 4.37.0-rc2 reference describes the ecosystem: **lean4checker** "Re-checks the stored
  `.olean` proofs through the kernel… it trusts that the .olean files are structurally correct"
  and "is prone to crafted invalid `.olean` files"; it recommends CI use via the lean-action
  GitHub Action with `lean4checker: true`. **con-leche** is "a verified kernel implemented in
  Lean", **con-ron** "a verified kernel implemented in Rust", **lean4lean** "an external,
  partially verified checker implemented in Lean, developed independently"
  (github.com/digama0/lean4lean), **nanoda** "an external checker implemented in Rust, developed
  independently" (github.com/ammkrn/nanoda_lib). — [Lean Language Reference 4.37.0-rc2](https://lean-lang.org/doc/reference/4.37.0-rc2/ValidatingProofs/)
- **Original 17M-line proof, Rubinstein's independent check** (Lean v4.33.1, commit 819816b2;
  Mathlib pinned 0df444a3; lean4export v4.33.0; nanoda commit 0da9f98): 175,187 of 175,187
  modules compiled with 0 errors; a 20-line driver `checklist/Main.lean` calling
  `replayFromImports` (copied from `LeanChecker.lean` at v4.33.1) accepted all 175,187 modules,
  0 rejected; `DepCheck.lean` collected 1,478,198 declarations in `riemannHypothesis`'s
  dependency closure over five runs of ~26 min and 93 GB each, with `sorryAx` **not** in the
  closure; lean4export produced a 61.6 GB export with exactly three axioms; nanoda checked
  1,484,729 declarations with no typechecker errors in 48 min 25 s on 128 threads, peak 78 GB. A
  plain `lake build` was estimated at ~17 hours, so a custom distributed scheduler (`coord.py`,
  `agent.py`) was used. — [Rubinstein, GRH Lean Check](https://mrubinst.github.io/grh-lean-verification/)
- **Sutherland's timings on the original proof** (Lean v4.36.0 for `lake comparator`): nanoda
  accepts, 27 min 42 s, 80 threads; Lean default kernel accepts, 48 h 3 min, one thread, 82.6 GiB
  peak (9 h 8 min with a tuned allocator); Lean paranoid kernel accepts, 72 h 20 min, one thread,
  98.8 GiB peak; `con-leche --verified` accepts, 3 min 15 s, 64 threads; `con-ron --compare`
  accepts, 7 min 6 s, 64 threads; lean4lean passes all 175,187 modules (five needed a raised step
  limit); `lake comparator` total 122 h 45 min. About 100 GB RAM and 70 GB disk needed. — [Sutherland, RH](https://math.mit.edu/~drew/grh/)
- **Version-gap limits Sutherland records on the original proof**: "Bundled con-leche and con-ron
  v4.36.0 declined the proof, which uses one reflexive inductive type. The `master` builds accept
  it. lean4lean bundled with v4.36.0 cannot read the v4.33 core library." — [Sutherland, RH](https://math.mit.edu/~drew/grh/)
- **Shorter proofs** (Lean v4.35.0, commit eb6cafb7; Mathlib 56a00585 of 13 Oct 2026), per-edition
  timings: `leanchecker` replay of all modules 12 min 0 s (803/803) and 12 min 8 s (794/794);
  con-leche bundled 1 min 16 s / 1 min 53 s; con-ron bundled 1 min 9 s / 1 min 16 s; lean4lean
  2 h 35 min 5 s with **332 GB peak** (readable) vs 28 min 39 s and ~7 GB (compact); Lean default
  kernel `--from-export` 29 min 29 s / 33 min 5 s; full `lake comparator --paranoid` 4 h 9 min 59 s
  (readable, of which ~2 h 40 min was lean4lean) vs 2 h 11 min 19 s (compact). — [Sutherland, short GRH](https://math.mit.edu/~drew/shortgrh/)
- A known lean4lean limit, recorded by Sutherland: it "reported an 'incompatible header' for the
  compiled files, so it was run on the exports only, not module by module." It also reports three
  fewer declarations per edition (216,568 vs 216,571; 204,580 vs 204,583), which the page
  attributes, unconfirmed, to four `Quot` constants being counted as one. — [Sutherland, short GRH](https://math.mit.edu/~drew/shortgrh/)
- Independent benchmarking exists: in the Lean Kernel Arena's in-progress round, con-leche passed
  94 tests and missed 3, taking ~17 min on the tutorial suite against ~27 min for the official C++
  kernel; the arena notes results are comparable only within a single round. — [Lean Kernel Arena](https://arena.lean-lang.org/)
- Lean4Lean's own basis is published: "Lean4Lean: Verifying a Typechecker for Lean, in Lean". — [arXiv 2403.14064](https://arxiv.org/abs/2403.14064)

### Inferences
- The practical lesson for a small project is the inverse of the headline: on a 17M-line proof
  the checkers cost days; on a ~800-file project they cost **minutes to a couple of hours**. For
  Tessella's Gilbreath modules (far smaller than 794 files), `lake check --paranoid` should be a
  minutes-scale job, which makes it CI-viable rather than a release-only ceremony.
- The lean4lean memory blowup (332 GB on one definition, `New.Variety.tiltTheory`) is the single
  strongest argument in the record for keeping definitions small and avoiding one monster term:
  the compact edition, which defines the same thing differently, needed ~7 GB.
- Version skew is the main operational hazard, not soundness. Since the checkers now ship *with*
  the toolchain, a project that pins one toolchain and uses that toolchain's bundled checkers
  sidesteps all of Sutherland's version-gap problems by construction.

### Gaps
- No source found gives the bundled checkers' exact upstream commits at v4.37.0-rc2; the
  toolchain binaries are present but their provenance was not checked here.

---

## Q4. The refactoring story: 17M → ~300k → ~76k lines, and what it implies for a proof spine

### Takeaway
The refactoring is real and the magnitudes check out, but the brief's round numbers are the
*code-line* counts, not total lines, and no source found names a tool or automated pass that
performed the reduction. It appears to have been a human-and-AI rewrite by Luke Sernau,
published as a single commit — not an output of a documented minimizer.

### Cited Findings
- Exact counts, from the only source that tabulates them:

  | | readable (`grh/`) | compact (`grh-compact/`) | original |
  |---|---|---|---|
  | Lean files | 803 | 794 | 175,187 |
  | Total lines | 477,124 | 112,827 | 17,374,215 |
  | **Code lines** | **299,902** | **76,149** | 15,531,759 |
  | Declaration records in export | 216,571 | 204,583 | — |
  | Export size (uncompressed) | 4,485,867,644 B | 5,172,274,528 B | — |

  "Code" means lines that are neither blank nor comment; "The original proof has no comments."
  — [Sutherland, short GRH](https://math.mit.edu/~drew/shortgrh/)
- The shorter versions were released 25 November 2026 by Anthropic researcher Luke Sernau. — [Wikipedia](https://en.wikipedia.org/wiki/Alp%C3%B6ge%27s_proof_of_the_Riemann_hypothesis); [Rubinstein index](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/)
- The repository `github.com/lsernau/grh-lean` has exactly **one commit**,
  `72fead102f663d5c7a407964a13dc0cf9d977207`, cloned 25 November 2026. — [Sutherland, short GRH](https://math.mit.edu/~drew/shortgrh/)
- The two editions prove the **same five theorems** as the 17M-line original: Mathlib's
  `RiemannHypothesis` plus four statements about zeros of ζ and Dirichlet L-functions. — [Sutherland, short GRH](https://math.mit.edu/~drew/shortgrh/)
- The reduction is only about **1.06× in exported declarations** (216,571 → 204,583) against
  ~4× in code lines and ~230× from the original. Export size actually *grew* slightly for the
  compact edition (5.17 GB vs 4.49 GB). — [Sutherland, short GRH](https://math.mit.edu/~drew/shortgrh/)
- Equivalence between editions was established structurally, not formally: `compare-closures.py`
  computed structural hashes of declarations in the challenge export and the original's export —
  "Of 50,232 shared names, 39,482 match and 10,750 differ. The five statements and the top-level
  definitions they depend on are the same terms in both." The page explicitly does **not**
  formally establish that the later Mathlib version is equivalent to the original's. — [Sutherland, short GRH](https://math.mit.edu/~drew/shortgrh/)
- `src/Statements.lean` "imports only Mathlib. It is byte-identical in both editions, and its four
  definitions are textually identical to those in the original proof." `explicit-statements.lean`
  prints the statements with `pp.all`, "and the output is identical in both editions."
  `Challenge.lean` "contains the only `sorry` uses, as placeholders for the proofs being
  compared." — [Sutherland, short GRH](https://math.mit.edu/~drew/shortgrh/)
- Exports were made on two separate machines from separate clones of the same commit and "matched
  byte-for-byte", with published sha256 digests (`baf221c8…6fc1` readable, `ab7b4223…115b`
  compact). — [Sutherland, short GRH](https://math.mit.edu/~drew/shortgrh/)
- A downstream reuse test exists: `schoenfeld-rh-lean` (commit `0e52d7b1`) proves in Lean that
  |ψ(x) − x| < √x log²x / (8π) for x ≥ 73.2 is equivalent to RH; `lake comparator --paranoid`
  returned "Your solution is okay!" in 6 min 19 s over 64,053 declarations, and an end-to-end
  project combining it with the compact edition's `riemannHypothesis` passed in ~2 h 26 min over
  206,292 declarations and 9,929 build jobs. The Schoenfeld repo "was written by AI agents" and
  bundles 24 of its own files plus 62 modules from PrimeNumberTheoremAnd. — [Sutherland, short GRH](https://math.mit.edu/~drew/shortgrh/)

### Inferences
- **The structural lesson for a proof spine**: what shrank 230× was *surface text*, while the
  declaration count barely moved. The reducible mass was repetition and inlining, not
  mathematical content. A spine should therefore be judged by its exported declaration graph, not
  its line count — and a project should expect that a kernel-clean proof can be enormous and
  still contain only a few hundred thousand real declarations.
- **The reusable artifact is the statement file, not the proof.** The thing that survived every
  refactor byte-identically is `Statements.lean`: ~16 lines, imports only Mathlib, textually
  identical across three independently written proof bodies. That is the unit worth freezing.
- **Structural hashing of the dependency closure is the practical equivalence tool.** Where two
  versions of a proof (or a proof before and after an AI refactor) must be compared,
  `compare-closures.py`-style structural hashes over exports are what the auditors actually used
  — and the 10,750/50,232 mismatch rate shows this is a diagnostic, not a proof of equivalence.

### Gaps
- **No source found names a tool or pass that produced the shorter versions.** No minimizer, no
  `polyrith`-style compression, no documented automated refactor. The single-commit repo gives no
  history to inspect. Any claim that the reduction was tool-driven is unsupported by what I found.
- Why the compact edition's *export* is larger than the readable one's despite 4× fewer code
  lines is not explained by any source I read.

---

## Q5. How the Formal Papers index tracks statement-faithfulness caveats

### Takeaway
DeepMind's Formal Papers separates "kernel says no `sorry`" from "a human says the statement
means what the paper means", and tracks the second in per-paper README notes plus a
`formalization.yaml` with explicit axiom and fidelity fields. Its most transferable inventions
are **megatheorems** (named, axiom-backed external results that show up in `#print axioms`) and
**non-vacuity witnesses / totalization guards** as required review gates.

### Cited Findings
- Site-wide caveat banner: "Formalizations and notes are AI-generated experimental research
  artifacts." Lean 4 kernel typechecking confirms proofs contain no `sorry`; however statement
  faithfulness, cited megatheorem formulations, and formalization remarks "require human
  verification." The caveats "are not claims that the source papers contain errors." — [Formal Papers](https://google-deepmind.github.io/formal-papers/)
- README section "Formalization Accuracy: Expect Mistakes" states "we expect there to be mistakes
  in the formalization process" — proofs are kernel-checked, but "definitions and theorem
  statements can still misstate, oversimplify, specialize, or otherwise diverge" from the
  intended mathematics. On megatheorems: "any misformulation in a megatheorem statement is not
  caught by proof checking and could affect downstream results." Users are told to "verify
  definitions, statements, and axiom dependencies carefully before relying on them." Per-paper
  `README.md` notes "are overwhelmingly minor issues" and "should not be read as claims of errors
  in the source papers." — [Formal Papers README](https://raw.githubusercontent.com/google-deepmind/formal-papers/main/README.md)
- Mechanisms: megatheorems are tagged `@[megatheorem]`, "backed by a private axiom", with
  transitive dependents tagged `@[megatheorem_corollary]`; when a megatheorem is proved its axiom
  is discharged and downstream dependencies drop out. A paper's `formalization.yaml` records the
  union of axiom dependencies in `status.axioms` using public theorem names for megatheorems.
  Audit commands are `lake exe axioms --root Papers` for a paper and `#print axioms` for a single
  declaration, "including megatheorem backing axioms". The build enables `warn.sorry` and
  `warningAsError`. — [Formal Papers README](https://raw.githubusercontent.com/google-deepmind/formal-papers/main/README.md)
- Review criteria (CONTRIBUTING): reviews check "statement faithfulness against the compiled
  source", plus "canonical carriers, non-vacuity and totalization guards, and axiom and conjecture
  hygiene". Authors must map every compiled definition, theorem and figure up to
  `\end{document}`; must audit each elaborated declaration with `#check`, inspect unfolded
  definition bodies, and run `#print axioms`; and must compare the README against the compiled
  source in a gitignored `.source/` directory. — [Formal Papers CONTRIBUTING](https://github.com/google-deepmind/formal-papers/blob/main/CONTRIBUTING.md)
- Required checks: "Zero `sorry`"; "Only standard Lean axioms plus documented `PaperLib`
  megatheorems"; "Non-vacuity witnesses and totalization guards". Pre-PR gates: `lake build`,
  `runLinter`, `module-system`, `lake exe axioms --root Papers`, `check_source_options.py`,
  `formalization_yaml.py validate`. Forbidden imports: `import Lean`, `import Lake`,
  `import Mathlib.Lean`, and cross-paper imports. — [Formal Papers CONTRIBUTING](https://github.com/google-deepmind/formal-papers/blob/main/CONTRIBUTING.md)
- Caveat recording: each paper's README has a `## Formalization Notes` section "for clarified
  hypotheses or source discrepancies", plus a section-to-Lean map and a source-version notice;
  `formalization.yaml` has an optional `fidelity.divergences` field (the guide says to leave it
  unset by default); `.lean` files carry attribution headers; version upgrades require
  `formalization.yaml`, README, `.lean` headers and TeX citations to be updated together. — [Formal Papers CONTRIBUTING](https://github.com/google-deepmind/formal-papers/blob/main/CONTRIBUTING.md)

### Inferences
- "Non-vacuity witnesses" is the name of the discipline that note 12 is missing. Formal Papers
  makes it a **merge gate**, not a remark: you may not land a theorem over a hypothesis-bearing
  structure without exhibiting something that satisfies it.
- The `@[megatheorem]` pattern — an externally-sourced fact entered as a *named, axiom-backed,
  grep-able* declaration rather than as an anonymous structure field — is directly applicable to
  the Gilbreath certificate's trusted inputs (`early`, `oldCut`, `gaps`, `witnesses`). It makes
  the trusted surface show up in `#print axioms` instead of hiding in a hypothesis.

### Gaps
- The Atlas and Catalog pages' per-paper caveat rendering was not retrieved; the README fetch did
  not cover Atlas/Catalog, and no listed paper entries were visible from the index page.

---

## Q6. Statement-level risks the verifiers highlighted — and how they bear on the 4e18 certificate

### Takeaway
Every verifier reached the same conclusion: the kernel result is strong and the *statement* is
the weak point. The specific vacuity objection raised against the RH proof — a predicate on the
dependency route that is definitionally `True` — is the same failure mode note 12 describes for
the 4e18 certificate, and it was resolved there only by a dependency-closure audit, not by the
kernel.

### Cited Findings
- Sutherland's scope caveat on the original: the five theorems "have no hypotheses to their left";
  conditional lemmas such as `rh_of_every` "exist internally, but the final term discharges them."
  — [Rubinstein, GRH Lean Check](https://mrubinst.github.io/grh-lean-verification/)
- Sutherland's faithfulness caveat, verbatim in substance: "Lean accepting the proofs shows the
  five theorems follow from the three standard axioms in Lean. It does not show that a
  mathematician has read or validated the argument." And: "The checks establish the statements as
  Lean elaborates them. Whether they faithfully express RH and GRH for Dirichlet L-functions
  requires reading `Statements.lean` and Mathlib's definitions of `riemannZeta`,
  `DirichletCharacter.LFunction`, and `RiemannHypothesis`." — [Sutherland, short GRH](https://math.mit.edu/~drew/shortgrh/)
- Rubinstein's static audit script `audit.sh` searched for exactly: `axiom`, `sorry`, `admit`,
  `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, and unchecked
  declaration-adding calls; custom metaprogramming was read by hand. The page calls this "only a
  first filter" and says "The text scan is not authoritative; the axiom check, compile, replay,
  and nanoda results are." — [Rubinstein, GRH Lean Check](https://mrubinst.github.io/grh-lean-verification/)
- Sutherland's source scan on the shorter proofs covered a wider list: "Neither edition contains
  `axiom`, `native_decide`, `#eval`, `unsafe`, `opaque`, `implemented_by`, `extern`, `initialize`,
  custom `elab`/`macro`/`syntax`, or kernel-related options. This is a text search, not a proof."
  — [Sutherland, short GRH](https://math.mit.edu/~drew/shortgrh/)
- Lean's 4.37.0-rc2 reference on native evaluation: axioms with `_native` in their names mean
  native evaluation is used; `decide +native` "uses the native compiler (`#eval`) and admits the
  result via an axiom"; since **Lean 4.29.0**, `decide +native` and `bv_decide` each introduce a
  **dedicated axiom per computation**; `Lean.trustCompiler` was **removed in Lean 4.35.0**;
  `implemented_by`/`extern` — "Each replacement becomes part of the trusted code base, so it must
  be semantically equivalent to the original"; and critically, "External checkers cannot check
  native-evaluation proofs, because they lack access to the Lean compiler." `decide +kernel`
  "Reduces through the kernel instead of the elaborator. It ignores transparency, can unfold
  everything, and evaluates the `Decidable` instance only once." — [Lean Language Reference 4.37.0-rc2](https://lean-lang.org/doc/reference/4.37.0-rc2/ValidatingProofs/)
- Reproducibility hazards Sutherland found on the original: one module, `LocModel.olean`,
  "compiles to two different outputs. The difference is a bound-variable name in an
  auto-generated equation lemma"; and "Per-file hashes depend on the build path
  `/home/ubuntu/grh/src/lean`, so only same-path builds reproduce `project-oleans.sha256`." The
  standalone comparator run had "its `lake build` step satisfied by a stub" and compared against
  the author's own compile of `Challenge.lean`. — [Sutherland, RH](https://math.mit.edu/~drew/grh/)
- **The vacuity objection.** Eryk Schiller, "Does a Trivially True Predicate Invalidate a
  Kernel-Checked Proof? An Independent Build and Dependency Audit of the Alpöge Lean Archive for
  the Riemann Hypothesis", arXiv:2611.37492 (cs.LO, submitted 27 Nov 2026, non-peer-reviewed
  preprint). It summarizes a critique by Nielsen that "the formalization is flawed because its
  geometric witnesses are trivial or degenerate and some equalities hold by definition", and
  reports that "the geometry predicate on the theorem's dependency route is the constant predicate
  True." — [arXiv 2611.37492](https://arxiv.org/abs/2611.37492)
- Schiller's audit found: the build succeeded with the pinned toolchain and Mathlib cache; the
  statement is Mathlib's Riemann Hypothesis; axiom dependencies are exactly `propext`,
  `Classical.choice`, `Quot.sound`; two independent transitive traversals agreed exactly over
  ~1.48 million constants; **the `anyGeometry` constant is reached but the non-trivial predicate
  `geoOf` is not**; the geometric certificate "is constructed and transported, but the audit found
  no explicit elimination of it. The recursors of the types that hold it are not reached"; and the
  audit tool detects primitive projections and was validated on a synthetic development. — [arXiv 2611.37492](https://arxiv.org/abs/2611.37492)
- Schiller's conclusion: "trivially inhabited predicates, definitional equalities, and explicitly
  assigned intermediate quantities do not, by themselves, invalidate a theorem accepted by a sound
  verification chain." The paper explicitly does not certify the proof, does not show the
  geometric certificate is removable, does not identify the archive's mathematical mechanism, and
  did not reproduce others' kernel verification. — [arXiv 2611.37492](https://arxiv.org/abs/2611.37492)
- Comparator's own documented hole, restated here because it is the closest formal statement of
  the risk: "Definition holes are gameable. A solution can define a `Prop` hole to be the
  conjecture itself"; such holes "must always be checked with an additional (potentially human)
  verifier." — [comparator README](https://raw.githubusercontent.com/leanprover/comparator/master/README.md)
- **The Tessella parallel, from the project's own notes.** Note 12 records that `census_wall`
  says: "for **any** sequence `a : Nat → Nat` satisfying the structure `Arithmetic completeCensus a`,
  the restored triangle has a 1 at the start of every row from 1 to 95,676,260,903,887,606. Lean
  never defines the primes or mentions them. The link 'a j = (p_j − 1)/2' is made only in the
  README. So the kernel checks the implication; every fact about the primes is a hypothesis
  vouched for by an outside program or publication." Seven hypothesis fields are tabulated
  (`first`, `early`, `oldCut`, `gaps`, `launchGaps`, `witnesses`, `Cutoff`), with `oldCut`
  called "the heaviest trusted input" — "a depth claim over 6 × 10^15 positions that no one but
  Sponaugle has computed." — `/workspaces/Tessella/docs/research/gilbreath/12-certificate-4e18.md`

### Inferences
- Note 12's situation is **strictly worse than** the RH objection in one respect and **better** in
  another. Worse: the RH critics were arguing about whether an internal predicate was vacuous,
  whereas `census_wall` is openly and by design a bare implication whose antecedent nobody has
  exhibited in Lean — there is no `∃ a, Arithmetic completeCensus a` and no definition of the
  primes, so the theorem is formally compatible with the antecedent being unsatisfiable. Better:
  note 12 *says so plainly*, which is exactly the "honest proof boundary" the late-2026 standards
  ask for; the RH archive did not, and had to be reverse-engineered by a third party.
- The audit technique Schiller used is the one Tessella should adopt against its own structures:
  walk the dependency closure and ask **which constants are actually reached and which recursors
  are eliminated**, not merely which axioms appear. `check_headline_axioms` already walks exactly
  this closure (`collectDeclAxioms` traverses `getUsedConstantsAsSet`, inductive constructors and
  recursor rules) — so the machinery for a reachability report is already written and is being
  used only to filter for axioms.
- Native evaluation is a non-issue for Tessella and should be stated as such: the existing audit
  rejects `Lean.ofReduceBool`, the per-computation `_native` axioms since 4.29.0 make any native
  use visible in `#print axioms`, and note 04 already records the policy ("Large finite checks
  must go through kernel `decide` or committed certificates, as the periodic symmetry witnesses
  do"). The reference manual's "External checkers cannot check native-evaluation proofs" is the
  reason this policy is load-bearing: a single `native_decide` would make `lake check --paranoid`
  meaningless for that declaration.

### Gaps
- Nielsen's original critique was not located as a primary source; it is known here only through
  Schiller's summary of it.
- Whether any verifier has since exhibited a non-vacuity witness for the RH archive's geometric
  structures is unresolved — Schiller says the recursors are not reached and leaves the
  mathematical mechanism unexamined.

---

## Q7. Is the proof accepted by the community as of 24 December 2026?

### Takeaway
The *formal verification* is settled and uncontested; the *mathematical acceptance* is not.
As of 24 December 2026 there is no complete human-readable account in a journal, no Clay prize
evaluation, and an active public dispute — so the honest summary is "machine-checked, accepted as
kernel-valid, not yet accepted as understood."

### Cited Findings
- "As of December 2026, no complete human-readable account had been published in an academic
  journal." — [Wikipedia](https://en.wikipedia.org/wiki/Alp%C3%B6ge%27s_proof_of_the_Riemann_hypothesis)
- "The Clay Mathematics Institute said it would wait at least two years before evaluating the
  prize." Wikipedia cites a Clay Mathematics Institute update dated 4 December 2026 and a BBC
  article of 2 December 2026 headlined "Institute unsure AI-assisted mathematician can claim $1m
  prize." — [Wikipedia](https://en.wikipedia.org/wiki/Alp%C3%B6ge%27s_proof_of_the_Riemann_hypothesis)
- Reactions are recorded from James Maynard, Martin Bridson and Terence Tao; "Others raised
  concerns about the clarity of the document, the role of AI, and how credit should be assigned."
  Cited sources include Scott Aaronson's blog (20 Nov 2026), Terence Tao's blog post (20 Nov 2026)
  and Daniel Litt's posts on X (22 Nov 2026). — [Wikipedia](https://en.wikipedia.org/wiki/Alp%C3%B6ge%27s_proof_of_the_Riemann_hypothesis)
- Later disputes cited: a competing OpenAI preprint on the extended Riemann hypothesis (Dec 2026);
  Scientific American, "Math war erupts as OpenAI undercuts Anthropic proof claims" (12 Dec 2026);
  and a Quanta piece on "evidence of intentional obfuscation" (17 Dec 2026). An El País article
  (24 Nov 2026) covers "250,000 AI-generated pages"; Alpöge's 23 Nov post on X describes that
  figure as a joke. — [Wikipedia](https://en.wikipedia.org/wiki/Alp%C3%B6ge%27s_proof_of_the_Riemann_hypothesis)
- Human-readable reconstructions are in progress but incomplete: an expository account on arXiv
  (2612.09198) and a natural-language reconstruction on GitHub dated 20 December 2026 whose README
  "states that the manuscript does not yet constitute a proof of the Riemann hypothesis
  independent of the Lean development." — [RH-Alpoge-Reconstruction](https://github.com/jimjamzola/RH-Alpoge-Reconstruction); [arXiv 2612.09198](https://arxiv.org/pdf/2612.09198)
- A further analysis paper exists: "Recombining earlier mathematics in an AI-assisted proof: The
  Alpöge-Claude Lean proof of the Riemann hypothesis", arXiv:2612.00887. — [arXiv 2612.00887](https://arxiv.org/abs/2612.00887)
- The scope limit is uniform across verifiers: "The scope is Dirichlet L-functions only. Dedekind,
  Hecke and general automorphic L-functions were not checked." RH is the N = 1 case. — [Sutherland, RH](https://math.mit.edu/~drew/grh/); [Rubinstein, GRH Lean Check](https://mrubinst.github.io/grh-lean-verification/)
- Scientific American reported the result was later verified by independent researchers; the Lean
  community is maintaining a repository for the proof and checking it against several toolchain
  setups. — [Scientific American](https://www.scientificamerican.com/article/anthropic-mathematician-claims-to-prove-riemann-hypothesis-most-famous-problem-in-all-of-math/); [Hacker News thread](https://news.ycombinator.com/item?id=50574968)

### Inferences
- The split is the whole point for Tessella's purposes: the verification protocol is what became
  standard in late 2026 *precisely because* mathematical acceptance lagged. The protocol's job is
  to make "the kernel accepts it" a cheap, reproducible, third-party-auditable claim so that
  disputes can be about the mathematics instead of about the build.

### Gaps
- I did not retrieve the Quanta (17 Dec) or Scientific American (12 Dec) articles directly, so the
  "intentional obfuscation" allegation is known only via Wikipedia's citation of the headline. Its
  substance is unverified here and should not be reported as established.
- No source found states a formal community consensus or journal acceptance either way.

---

## Q8. Is there a recommended template for a "statement file" a third party can audit in minutes?

### Takeaway
Yes, and it is the most transferable artifact in the whole episode. The convention that emerged is
a three-file split — `Statements.lean` (imports only Mathlib, no proofs, a few dozen lines),
`Challenge.lean` (the same statements with `sorry`), and `explicit-statements.lean` (prints them
with `pp.all`) — plus a `comparator.json` naming the theorems and the permitted axioms.

### Cited Findings
- "the community has added a file that isolates the statement of the Riemann Hypothesis and
  imports only Mathlib." — [Lean community blog](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)
- "The GRH statements sit in a **16-line `Statements.lean`** that imports only Mathlib." — [Rubinstein, GRH Lean Check](https://mrubinst.github.io/grh-lean-verification/)
- "`src/Statements.lean` imports only Mathlib. It is byte-identical in both editions, and its four
  definitions are textually identical to those in the original proof." "`src/Main.lean` contains
  the five theorems. The theorem names and permitted axioms in `comparator.json` match the
  original." "`explicit-statements.lean` prints the statements with `pp.all`, and the output is
  identical in both editions." "`Challenge.lean` contains the only `sorry` uses, as placeholders
  for the proofs being compared." — [Sutherland, short GRH](https://math.mit.edu/~drew/shortgrh/)
- The original's artifacts are published for inspection as `explicit-statements.lean` (elaborated
  statements with `pp.all` plus dependency lists) and `comparator.json`. — [Sutherland, RH](https://math.mit.edu/~drew/grh/)
- Formal Papers' analogue: forbidden imports are `import Lean`, `import Lake`, `import Mathlib.Lean`
  and cross-paper imports; authors must audit each elaborated declaration with `#check` and inspect
  unfolded definition bodies. — [Formal Papers CONTRIBUTING](https://github.com/google-deepmind/formal-papers/blob/main/CONTRIBUTING.md)
- Comparator's own file-layout convention: `Challenge.lean` holds the target theorems with `sorry`
  and is owned by the challenge author; `Solution.lean` restates the same theorems with real
  proofs; both must import the default prelude; both must be declared as `lean_lib` targets in the
  lakefile. — [comparator README](https://raw.githubusercontent.com/leanprover/comparator/master/README.md); [Zulip](https://leanprover-community.github.io/archive/stream/113488-general/topic/Does.20anyone.20use.20Comparator.3F.html)

### Inferences
- The auditable minute-scale unit is: *a file short enough to read in one screen, importing only
  a vetted library, containing no proofs, whose `pp.all` elaboration is published alongside it.*
  The `pp.all` dump is what closes the gap between "this reads like RH" and "this elaborates to
  RH" — it defeats notation shadowing, local instances and implicit-argument surprises.

### Gaps
- No source publishes a literal skeleton template file; the convention is reconstructed from the
  three audit pages' descriptions of what the RH projects contain.

---

## Q9. Which tools exist as of December 2026, do they work on Lean v4.37.0-rc2, and the concrete checklist for the Gilbreath modules

### Takeaway
**Everything needed already ships with the Tessella toolchain.** I verified that Lean v4.37.0-rc2
provides `lake comparator`, `lake check`, and the bundled binaries `con-leche`, `con-ron`,
`lean4lean`, `nanoda_bin`, `leanchecker`, `leanchecker-paranoid` and `leanexport`; `bwrap` is
installed. Nothing needs to be cloned or built. The one real gap that no tool can close is the
non-vacuity of hypothesis-bearing structures.

### Cited Findings (local verification, 24 Dec 2026)
- `proofs/lean-toolchain` is `leanprover/lean4:v4.37.0-rc2`; `lake --version` reports
  `Lake version 5.0.0-src+97c12b4 (Lean version 4.37.0-rc2)`. `proofs/lakefile.toml` pins Mathlib
  at `rev = "v4.37.0-rc2"` and declares nine `defaultTargets` including
  `Tessella.Proofs.Core` and `Tessella.Proofs.Dynamics` (which contain every `Gilbreath*` research
  module) plus `check_float_boundary`.
- `lake --help` lists both `comparator` ("judge a solution against a challenge") and `check`
  ("check this project against external checker(s)").
- `/home/node/.elan/toolchains/leanprover--lean4---v4.37.0-rc2/bin` contains `con-leche`,
  `con-ron`, `lean4lean`, `nanoda_bin`, `leanchecker`, `leanchecker-paranoid`, `leanexport`.
  **None is on `PATH`** — `/home/node/.elan/bin` carries only `lean`, `lake`, `leanc`,
  `leanchecker`, `leanmake`, `lean-beam`, `lean-beam-mcp`, `elan`. `bwrap` is at `/usr/bin/bwrap`;
  `landrun` is absent (and not needed, since the in-core comparator uses bubblewrap).
- Sutherland documents the exact PATH fix this implies: `PATH="$(dirname "$(elan which lean)"):$PATH" lake comparator --paranoid`
  — "Without it, the run stops with '`nanoda` kernel `nanoda_bin` was not found'." He also notes
  `ulimit -s unlimited`, and `ulimit -n 65536` for `lake exe cache get` on many-core machines. — [Sutherland, short GRH](https://math.mit.edu/~drew/shortgrh/)
- Existing coverage in `proofs/Tools/CheckHeadlineAxioms.lean`: `allowedAxioms` is
  `[propext, Classical.choice, Quot.sound]`; `researchModules` lists 17 modules (13 of them
  `Gilbreath*`); `collectDeclAxioms` walks the transitive closure over `getUsedConstantsAsSet`,
  inductive constructors and recursor-rule RHSs; it checks every ledger entry resolves, lives in
  its declared module, and that **every theorem** in the research modules uses only the three
  axioms. It also calls `Tools.FloatBoundary.check` first.
- `proofs/docs/research/gilbreath/04-proof-loop-prover-plan.md` already records three planned
  rails: `check_headline_axioms --all` (whole-project scan for `sorryAx` and non-standard
  axioms), a new `check_signatures` exe with a committed `proofs/frozen-signatures.json`
  (declaration → type hash), and tier-evidence name resolution. It also records the policy that
  "`native_decide` would add the axiom `Lean.ofReduceBool`, which the existing audit already
  rejects."

### The checklist (ordered; each item states its delta over `check_headline_axioms`)

**Tier 0 — already done.** Transitive axiom closure over all theorems in 17 research modules,
restricted to `propext`/`Classical.choice`/`Quot.sound`; ledger declarations resolve and live in
their declared modules; Float boundary check. Note 12 also already does the one-off hygiene pass
by hand (`#print axioms`, grep for `sorry`/`native_decide`/`axiom`/`implemented_by`/`extern`).

1. **Add an explicit `sorryAx` assertion.** *Delta:* today `sorryAx` is only caught incidentally —
   it is an axiom and so trips the allow-list, but nothing names it, and a `sorry` inside a `def`
   reached by a theorem produces a confusing "non-standard axiom" message. Rubinstein's audit
   makes `sorryAx` a named, separate check over the dependency closure, and Formal Papers enables
   `warn.sorry` + `warningAsError` at build time. Cheapest possible change; do it first.
   — [Rubinstein](https://mrubinst.github.io/grh-lean-verification/), [Formal Papers README](https://raw.githubusercontent.com/google-deepmind/formal-papers/main/README.md)

2. **Write `proofs/Tessella/Proofs/Core/GilbreathStatements.lean`** — statements only, no proofs,
   importing only Mathlib (or nothing, for the Mathlib-free modules), one screen long, byte-stable
   across refactors. *Delta:* the audit tool checks that a theorem *lives in* a module; it cannot
   check that the statement is readable in isolation. This is the artifact that survived all three
   RH proof versions byte-identically and is what a third party actually reads.
   — [Sutherland, short GRH](https://math.mit.edu/~drew/shortgrh/), [Rubinstein](https://mrubinst.github.io/grh-lean-verification/)

3. **Emit `explicit-statements` with `pp.all`** and commit the output. *Delta:* nothing today shows
   what the statements *elaborate to*. `set_option pp.all true in #check Tessella.Proofs.Core.…`
   for each frozen declaration, plus its dependency list. This is the minutes-to-audit artifact,
   and it would have exposed the RH archive's `anyGeometry`-vs-`geoOf` issue at a glance.
   — [Sutherland, RH](https://math.mit.edu/~drew/grh/)

4. **Non-vacuity witnesses for every hypothesis-bearing structure — the highest-value item.**
   For each structure like `Arithmetic completeCensus a`, require a companion theorem
   `∃ a, Arithmetic completeCensus a` (or a concrete `instance`/`example`), and fail the audit if a
   theorem's hypotheses include a structure with no witness in the project. *Delta:* this is the
   one class of defect the kernel, the axiom audit, and all five external checkers are blind to by
   construction — comparator's README says definition holes "must always be checked with an
   additional (potentially human) verifier", and Formal Papers makes "non-vacuity witnesses and
   totalization guards" a merge gate. Note 12's `census_wall` is exactly this shape: Lean never
   defines the primes, so the theorem is formally consistent with its antecedent being empty.
   — [comparator README](https://raw.githubusercontent.com/leanprover/comparator/master/README.md), [Formal Papers CONTRIBUTING](https://github.com/google-deepmind/formal-papers/blob/main/CONTRIBUTING.md), [arXiv 2611.37492](https://arxiv.org/abs/2611.37492)

5. **Name the trusted inputs as declarations, megatheorem-style.** Convert note 12's seven
   hypothesis fields (`early`, `oldCut`, `gaps`, `launchGaps`, `witnesses`, …) from anonymous
   structure fields into named, attributed, individually-citable declarations with their external
   source recorded in the header. *Delta:* today the trusted surface is visible only in a markdown
   table; under the `@[megatheorem]` pattern it becomes grep-able and shows up in a machine audit.
   — [Formal Papers README](https://raw.githubusercontent.com/google-deepmind/formal-papers/main/README.md)

6. **Run `PATH="$(dirname "$(elan which lean)"):$PATH" lake -d proofs check --paranoid --json`.**
   This builds the default targets in a `bwrap` sandbox, exports them, and replays through Lean's
   kernel plus `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche` and `con-ron`, erroring
   on any non-standard axiom. *Delta over `check_headline_axioms`*: the existing audit asks Lean
   *about* the environment Lean itself built; `lake check` re-derives the same conclusion from an
   inert export through **five independently-written kernels**, and never loads project `.olean`
   files into Lake's address space. Prerequisites already satisfied: `bwrap` installed,
   `lake-manifest.json` present, default targets declared. Expect minutes, not hours, at this
   project's size (794 Lean files took 2 h 11 m only because of the RH proof's declaration count;
   con-leche and con-ron were 1–2 minutes each). Exit code 2 means it could not start.
   — verified locally; [Sutherland, short GRH](https://math.mit.edu/~drew/shortgrh/)

7. **Freeze statement type-hashes** (`check_signatures` + `frozen-signatures.json`, already planned
   in note 04). *Delta:* the audit cannot detect a weakened statement. This is the defence against
   the AI-repair loop "fixing" a proof by editing the theorem — and it is what makes items 2 and 3
   meaningful over time.

8. **Keep the source scan, with the full late-2026 keyword list.** Rubinstein's was `axiom`,
   `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, unchecked
   declaration-adding calls; Sutherland added `#eval`, `initialize`, custom `elab`/`macro`/`syntax`,
   and kernel-related options. *Delta:* note 12's grep covers five of these. Both verifiers stress
   it is "only a first filter" and "not authoritative" — but custom `elab`/`macro` and
   `initialize` are the routes an axiom-audit can miss, and any `native_decide` would make item 6's
   external checkers inapplicable to that declaration.
   — [Rubinstein](https://mrubinst.github.io/grh-lean-verification/), [Sutherland, short GRH](https://math.mit.edu/~drew/shortgrh/), [Lean Language Reference 4.37.0-rc2](https://lean-lang.org/doc/reference/4.37.0-rc2/ValidatingProofs/)

9. **A reachability report, not just an axiom report.** Reuse `collectDeclAxioms`'s existing
   closure walk to print *which* constants and recursors a headline theorem actually reaches, and
   flag predicates that reduce to `True`. *Delta:* this is precisely the audit Schiller had to
   write from scratch for the RH archive; Tessella already has the traversal and uses it only to
   filter axioms. Low cost, and it is the only mechanical signal for item 4.
   — [arXiv 2611.37492](https://arxiv.org/abs/2611.37492)

10. **Two-machine byte-identical export, for anything published.** `leanexport` the frozen
    declarations on two clean clones and publish the sha256. *Delta:* nothing today is
    reproducible by a third party. Caveats to expect, from the record: per-file `.olean` hashes
    depend on the build path, and at least one RH module compiled to two different outputs
    differing in an auto-generated equation lemma's bound-variable name — so hash the **export**,
    not the `.olean` files.
    — [Sutherland, RH](https://math.mit.edu/~drew/grh/), [Sutherland, short GRH](https://math.mit.edu/~drew/shortgrh/)

11. **`lake comparator` — only if a third party supplies a proof.** Needs `Challenge.lean` and
    `Solution.lean` as separate `lean_lib` targets, a `comparator.json` (`challenge_module`,
    `solution_module`, `theorem_names`, `permitted_axioms`, optional `definition_names` and
    `external_kernels`), a clean build with no pre-existing `.lake`, and a non-privileged user.
    *Delta over item 6:* none, for self-authored proofs — `lake check` is `lake comparator` minus
    the challenge. Worth standing up only when the Prover-agent loop of note 04 means the proof
    body is written by something that did not write the statement; then the challenge/solution
    split is a genuine structural guarantee rather than ceremony.
    — verified locally; [comparator README](https://raw.githubusercontent.com/leanprover/comparator/master/README.md)

12. **CI shape.** `lean4checker` in CI via lean-action with `lean4checker: true` is Lean's own
    recommendation; for Tessella, `lake check --paranoid` subsumes it. Put items 1, 6, 7 and 8 in
    CI; keep items 3 and 10 as release-time artifacts.
    — [Lean Language Reference 4.37.0-rc2](https://lean-lang.org/doc/reference/4.37.0-rc2/ValidatingProofs/)

### Inferences
- The gap between Tessella's current audit and the late-2026 standard is **not** about axioms —
  the existing tool is, if anything, stricter than Rubinstein's `#print axioms` pass because it
  covers every theorem in 17 modules rather than five headline theorems. The gap is entirely about
  (a) *independent* re-checking (item 6, now free), (b) statement legibility and stability
  (items 2, 3, 7), and (c) non-vacuity (items 4, 5, 9), which is the only part no tool solves.
- Items 1, 6 and 8 are a day's work at most and close most of the distance. Item 4 is the one that
  would actually change what the Gilbreath results mean.

### Gaps
- I did not run `lake check --paranoid` (the brief forbids long builds), so its actual runtime and
  memory on the Gilbreath modules are unmeasured. The RH figures give an upper bound only.
- Whether `lake check` tolerates `proofs/`'s subverso dependency inside the `bwrap` sandbox is
  untested; the sandbox resolves dependencies internally and cannot write to the project
  directory, and subverso is a git dependency rather than a registry one.
- No documentation found states which upstream commits the v4.37.0-rc2 bundled checkers were
  built from, so the "declined / version gap" risks Sutherland hit at v4.36.0 cannot be ruled out
  by inspection — only by running item 6.
