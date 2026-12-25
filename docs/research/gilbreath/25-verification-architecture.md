# Verification architecture: what a kernel-checked result does and does not establish

Written 24 December 2026. Not a Gilbreath result. It records the verification standard set by
the December 2026 Riemann/ERH episode and what this project should take from it, because the
Gilbreath modules are now large enough, and the probability layer's hypotheses conditional
enough, that "the kernel accepts it" has stopped being the interesting claim.

The source is **Tokuhiro Eto, *Reading OpenAI's Proof of the Extended Riemann Hypothesis: An
Introduction to Arithmetic Tensor Geometry*, [hexagon:2612.01637v1](https://hexagonmath.org/abs/2612.01637v1)**
(13 December 2026), §10 ("Formalization, verification scope and limitations").

**Cite the identifier carefully.** It is a hexagonmath.org identifier, embedded in the PDF as a
`MathLakeRepositoryStamp`, *not* an arXiv one; hexagonmath.org uses the same `YYMM.NNNNN` format,
and **arXiv:2612.01637 is an unrelated paper** (Bolotov–Munyaev–Osipov–Smirnov on chimera states
in the Kuramoto–Battogtokh model, 1 December 2026). Any citation of this work as "arXiv
2612.01637" is wrong.

**Weigh it accordingly.** The hexagon record labels it "Primarily AI-generated text" with "Human
understanding: some parts", and its own §12 adds that the reading, the numerical checks, the
verification runs and the drafting were done with AI tools under a human author's direction. So
it is weaker provenance than a named-author paper, and weaker than this note's reliance on it
would suggest at a glance — it is used here because its §10 is the most detailed public account
of a verification run of this kind, not because of its authority. Treat every figure below as a
report to be reproduced, not a result. Where this note cites figures they are Eto's, at commit
`0a7d702` with Lean v4.34.1 pinned.

## Three questions, and the project answers one

> "Three different questions can be asked about a formal proof: (i) does the Lean kernel accept
> the proof, and from which axioms; (ii) do the proved theorems have exactly the types of the
> challenge statements; and (iii) do the challenge statements say what mathematicians mean …?
> Machine checks answer the first two; the third is a question of mathematical meaning."

| Question | Eto's answer | This project |
| --- | --- | --- |
| (i) Kernel accepts it, from which axioms | `#print axioms` on the five theorems plus eleven key internal theorems, and an environment scan: only `propext`, `Classical.choice`, `Quot.sound` | **Done, and stricter.** `check_headline_axioms` audits every theorem in 17 research modules (2,118 as of today), not a headline handful |
| (ii) Proved theorems have the stated types | Comparator on both challenge files; `leanchecker --fresh`; `lean4lean` | **Not done.** No statement file, no independent replay. Note 04 plans `check_signatures` (type hashes), which is adjacent but answers stability, not faithfulness |
| (iii) The statements mean what they should | A hand-written `StandardERH.lean` stating textbook ERH independently of the challenge file, plus audit lemmas, plus human reading | **Not done, and prose-only.** The corpus states its proof boundaries in markdown |

Question (iii) is where the real risk sits, and it cannot be fully mechanized: it "compares
formal definitions with textbook ones". But it can be *supported* in Lean, and Eto shows how.

## The junk-value hazard, and why it applies here

Eto's worked example is sharp. Mathlib's `NumberField.dedekindZeta` is only the Dirichlet
series; outside `Re s > 1` **it takes the junk value 0**. So the challenge statement — every
zero of any holomorphic `Z` agreeing with the series has real part ½ — "read in isolation …
would be vacuous if no such `Z` existed". Their remedy was to state the textbook theorem
independently, prove the hand-written series equals Mathlib's at every `s`, prove the two
statements equivalent in both directions, and prove the challenge statement non-vacuous.

Lean's `ℕ` has the same shape of hazard everywhere this project works: subtraction truncates
and division floors, both silently and totally. `halfGap` is `(p_{n+2} − p_{n+1}) / 2` on `ℕ`;
it is correct only because the primes increase, which is a theorem, not a typing fact. A reader
cannot tell a statement that says what we mean from one that is accidentally about truncation
without tracing the definitions — which is exactly what a statement audit is for.

## Non-vacuity is the one defect class nothing else catches

The kernel, the axiom audit and every external checker are blind to it by construction. Eto's
treatment of the Hecke and Artin statements is the template:

> "An existential statement of this kind could be satisfied trivially by a degenerate choice.
> **Our audit rules this out in Lean.**"

and for ERH, "that the challenge statement is not vacuous, since an admissible `Z` exists for
every number field, in every universe, and is unique on `ℂ∖{1}`".

This project already does the work by hand. [Note 21](21-non-vacuity.md) builds real witnesses
(`witness`, `witness2`, `witness3`) for the uniform criterion and checks them in the kernel. Two
things are missing. First, it is a markdown ledger, so nothing fails when a new hypothesis-bearing
structure arrives without a witness. Second, note 21 records one open hole itself: the paper's
geometric form (`deterministic_criterion`, `_seq`, `_list`) has **no witness built**, only the
expectation that one of length about 5,000 with `L ≈ 15` exists.

Two incoming results make this urgent rather than tidy:

- **Proposition 4.1** ([note 23](23-probability-layer.md)) will arrive carrying a *conditional* escape hypothesis — the
  escape bound applied conditionally on the other entries. A conditional hypothesis with no
  inhabitant is a theorem about nothing.
- **`census_wall`** ([note 12](12-certificate-4e18.md)) is the cautionary case, and not ours: Lean never defines the
  primes there, so the theorem is formally consistent with `Arithmetic completeCensus` being
  unsatisfiable. Note 12 says so plainly, which is the honest boundary the standard asks for —
  but if this project ever takes on a statement of that shape, the gate should be mechanical.

## Reachability, not presence

Eto's §10.3 makes the distinction that our tooling currently misses:

> "Being imported is not the same as being used."

They computed every declaration reachable from the types and proof terms of the five theorems —
about 136,000, of which ~105,000 in Mathlib and 22,600 in the repository — against an import
closure of 1,081 files and 199,784 lines. **Seventy of those files contribute no declaration at
all**, including an entire probability library: 36 files entering through one import, none of
whose 1,041 declarations is used. In the ERH directory proper, 626 of 631 files contribute.

The same principle governs the trust-relevant scan in §10.6, which is wider than ours. After
removing comments and strings they find no `sorry`, `admit`, `axiom`, `native_decide`,
`implemented_by`, `extern` or `unsafe` — and then report what *is* there with its reachability:
one `opaque` constant with a provided value "whose type carries its own specification", eleven
`maxHeartbeats` settings, and 43 compiler-generated opaque constants in tactic code, "**none of
them reachable from the five theorems**".

**This project already computes the answer and throws it away.** `collectDeclAxioms` in
`proofs/Tools/CheckHeadlineAxioms.lean` walks `getUsedConstantsAsSet` transitively, plus
constructors and recursor rules, accumulating a `visited : Std.HashSet Name`. That set *is* the
reachable closure Eto's §10.3 reports; the function returns only the `.axiomInfo` hits and
discards it. Reporting reachability is therefore not new traversal work — it is returning
`visited` alongside the axioms, and it is what would distinguish a `maxHeartbeats` in dead tactic
code from one on the critical path.

## State the weak theorem; keep sharpness separate

The ERH formalization deliberately weakened both quantitative ends:

> `e(T) ≤ o(1)` became "bounded by a constant" (the witness in the source is 5), and
> `e(T) ≥ c₀A − o(A)` became "unbounded". "**This is all the contradiction needs.**"

This project has spent real effort in the other direction, taking the criterion's constant from
the paper's 100 through 17 and 6 to `sharpWindow L 2^(M−1)` ([note 20](20-deterministic-criterion.md)). That work stands as a
measurement — but [note 15](15-phase-b-obstruction-blocks.md) already records that the
scale-free form was never the binding one, and the window constant drifts *upward* like log s,
so constants were never going to close the gap. The lesson for the measure-theoretic step is to
let the formal statement be the weak one the argument consumes and carry sharpness as a separate,
optional layer, so Proposition 4.1 is not gated on threading constants through its first
encounter with `Measure.pi`.

## What the runs cost, and what they do not guarantee

| Check | What it does | Eto's result |
| --- | --- | --- |
| Build from source | 1,083 modules, hashes verified, Mathlib from the official cache | 11 min; only the five intended `sorry` placeholders, both in challenge files |
| `#print axioms` + environment scan | Five theorems and eleven internal ones | `propext`, `Classical.choice`, `Quot.sound` only |
| `leanchecker --fresh` | Every declaration replayed into a fresh kernel | No error, 16 min |
| `lean4lean` | A separate type checker **written in Lean** | No error, 17 min, 820,536 declarations |
| Comparator | Both challenge files | Accepted |

Minutes to tens of minutes, on one laptop — so the cost objection to doing this on the Gilbreath
modules does not survive contact with the numbers. Our own toolchain already ships
`leanchecker`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, `con-ron` and
`leanexport` in the pinned v4.37.0-rc2 directory, and `lake check` drives them; none is on
`PATH`, so prefix with `PATH="$(dirname "$(elan which lean)"):$PATH"`.

Eto is equally precise about what the runs do *not* give, and these caveats transfer:

- `leanchecker` "uses the same kernel implementation as Lean itself and guards against tampering
  with the environment, **not against kernel bugs**"; `lean4lean` guards against bugs in Lean's
  C++ kernel "while sharing the toolchain and the already produced compiled environment".
- Comparator's sandbox (`landrun`) is Linux-only; on macOS they used the unsandboxed shim, so
  "Comparator's guarantee is formally weaker". The modules had also been compiled before
  Comparator ran, contrary to one of its stated assumptions.
- nanoda was not run (it needs a Rust toolchain).
- "We did **not** verify that the Lean proof follows the paper step by step; that correspondence
  rests on reading the source."
- The trust base includes the kernel, the Mathlib binary cache, the compiler toolchain and the
  operating system.

## A worked precedent on this very problem

The Rule 102 certificate repository
([`sudodotslashsteph/gilbreaths-wall-finite-proof-lean`](https://github.com/sudodotslashsteph/gilbreaths-wall-finite-proof-lean),
MIT, pushed 13 December 2026) is the same result as [note 12](12-certificate-4e18.md)'s, and its
packaging already does several things this note recommends. Its headline theorem is literally
`Gilbreath.SponaugleGap1476.census_wall`, stated over `Arithmetic completeCensus a` with no
`∃ a` — so it sits in exactly the non-vacuity class described above — but around that statement:

- Five Lean modules with **no `sorry`, `axiom`, `native_decide`, `maxHeartbeats` or `opaque`** in
  the sources.
- A 270-byte `lean/Axioms.lean` whose whole job is `#check` and `#print axioms` on the headline
  theorem, with the expected triple written in the docstring as the pass criterion. A lighter
  pattern than an executable, and a reader can run it in one command.
- A certificate chain under `certificate/` that hashes every input: the published data, each Lean
  source file, **and the `lean` binary itself** (`lean_sha256`), with the toolchain pinned by
  version and commit. This project hashes Sponaugle's unit logs; it does not hash its compiler.
- `replay.sh`, and an explicit `scope` field in `certificate.json`: *"Lean proves the conditional
  induction. The prime ranks, residue bits, published data and witness evaluations are checked by
  external programs."*

That last field is note 12's own trust boundary, stated as machine-readable metadata rather than
prose. The post announcing it does overstate — its title says "Lean verified proof for all primes
below 4 × 10¹⁸" — but the artifact does not, and an earlier reading of this that called its trust
boundary "less honest" than note 12's was wrong: on the boundary itself the two agree, and the
certificate states it in the better format.

Figures worth reconciling against note 12, none of them a contradiction: `global_maximum_gap`
1476 and `launch_maximum_gap` 1248 (halving to note 12's 738 and 624); `published_head_checked_through_row`
**2113**, against note 12's `early` hypothesis of rows 1–1,199; a `residue_audit` of 10,800
centers over 43 ranges totalling 7,035,033,600 verified residues, which speaks to the per-window
rank audit note 12 flags as one of the certificate's weaker points; and the weakest window
located explicitly at `k = 325`, `l = 8656`, word `0104130244420600`, minimum weight 12. One
number to check rather than adopt: `prime_count` 6,155,058,500,885,866 against note 12's `oldCut`
index 6,155,058,500,885,864 — a difference of two, most likely a count-versus-index convention.

## What to do here, in order

1. **Run `lake check --paranoid --json` from `proofs/`** (with the `PATH` prefix above).
   Verified available here: the subcommand parses, `--paranoid` runs *five* bundled checkers —
   `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche` and `con-ron`. Two of those are not
   merely independent re-implementations: per the Lean FRO and Mathlib Initiative's joint
   statement of 21 November 2026, **`con-leche` and `con-ron` "come with a formal proof, relative
   to set theory, that they cannot accept a false proof"**, which is what "addresses concerns that
   Lean's logic itself might have flaws that the proof could exploit"
   ([Lean community blog](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)).
   Eto ran neither. That is the real argument for this step, and it is stronger than "more
   kernels". `proofs/lake-manifest.json` exists, which `lake check` requires because dependencies
   resolve inside the sandbox, and **nanoda runs** here, where Eto lacked a Rust toolchain.
   What this buys over the existing audit: it re-derives the axiom conclusion from an inert
   export through independently written kernels, which `check_headline_axioms` cannot do because
   it runs *inside* the environment it is auditing. Do not pass `--inadvisably-no-sandbox`.

   **Correction, 24 Dec — the sandbox does not work out of the box here, and an earlier version
   of this item said it did.** `bwrap` is at `/usr/bin/bwrap` and unprivileged user namespaces
   work, and `bwrap --ro-bind / / --dev /dev true` succeeds — but `lake check` fails at once with
   `bwrap: Can't mkdir /run/user: Read-only file system`, because this container has no
   `/run/user` and `/run` is not writable. Setting `XDG_RUNTIME_DIR` does not help. So the claim
   that "the sandbox is real" where Eto fell back to an unsandboxed shim was wrong as stated.

   It does work inside a namespace with a writable `/run`:

   ```sh
   unshare -rm --propagation private bash -c '
     mount -t tmpfs tmpfs /run && mkdir -p /run/user/1000 &&
     export PATH="$(dirname "$(elan which lean)"):$PATH" &&
     cd proofs && lake check --paranoid --json'
   ```

   **Run, 24 Dec. All five external checkers accept the proofs, and the project-wide
   invocation does not — for a reason that is about what gets exported, not about the proofs.**

   *What passes.* Export one proof module with `lake env leanexport
   Tessella.Proofs.Core.GilbreathLinearAvatar` (2 min 18 s, **2.72 GB** — an export is the whole
   environment, Mathlib included, so budget the disk), then
   `lake check --paranoid --json --from-export <file>` inside the wrapper above. **32 min 57 s,
   `"judgement": "accepted"`, `"sandboxed": true`**, with `check_axioms` reporting
   `Uses axioms: propext, Classical.choice, Quot.sound` and every kernel accepting:

   | Checker | Verdict | What it said |
   |---|---|---|
   | `con-leche` | success | `accepted 432682 declarations (--verified)` |
   | `con-ron` | success | `accepted 432682 declarations (--verified)` |
   | `nanoda` | success | `Skipped exported but unpermitted axioms ["sorryAx"]` |
   | `lean4lean` | success | an informational note on one Mathlib declaration |
   | Lean paranoid | success | — |
   | Lean default | success | — |

   That single module transitively carries the whole Gilbreath chain, so **432,682 declarations,
   the research modules among them, have now been replayed through five independently written
   kernels, two of them running `--verified`.** This is the thing `check_headline_axioms`
   structurally cannot do, since it runs inside the environment it audits.

   *What fails, and why it is not a proof problem.* `lake check --paranoid` on the project
   itself — building and exporting the default targets — ran 55 min 54 s and returned
   `"judgement": "failure"`. Five of six kernels failed with **empty stdout and stderr**, because
   `lake` passes them `--silent`; only `nanoda` spoke, and it reported skipping the unpermitted
   axiom `sorryAx`. In the same run `check_axioms` succeeded with the three standard axioms, and
   a repo-wide scan finds no `sorry`, no `native_decide`, no `ofReduceBool`, no
   `implemented_by` and no `extern`. The cause is `defaultTargets`: it lists the executable
   `check_float_boundary`, whose root `Tools.CheckFloatBoundary` reaches `Tools.FloatBoundary`
   and `import Lean`, so the exported environment carries Lean's elaborator — which uses
   `sorryAx`, as do Mathlib's own tactic files (`Mathlib/Tactic/ExtractGoal.lean`,
   `Mathlib/Lean/Expr/Basic.lean`, `Mathlib/Lean/Name.lean`). The same proofs pass when the
   export excludes the metaprogram: `leanchecker --from-export` on the clean export takes
   8 min 08 s and prints `Lean default kernel accepts the solution`.

   **So this note's own principle lands on the tooling.** "Reachability, not presence" is stated
   below as a rule for auditing proofs; here it is the checkers that report presence, and the
   result is a false alarm on a project whose theorems are clean. The operational lesson is to
   check an export of the proof libraries, not of the default targets, and never to read a
   `--silent` failure as a rejection of the mathematics without re-running the checker without
   that flag.

   **And a per-result opt-out is worth knowing about.** In `openai/math`'s own Lean tree,
   `lean/ComparatorChallenges/` holds 462 challenge configs, of which **450 set
   `"enable_nanoda": false`**. Two enable it (`ArtinParabolicIntersections`,
   `TraceIdealTransportSupport`) and ten omit the key. So for almost every result in that
   archive, one of the independent checkers is switched off in the config, which a reader sees
   only by opening the JSON. That is the reporting hazard this note is about, applied to the
   checkers themselves: "checked by Comparator" and "checked by every bundled kernel" are
   different claims, and a run log should say which checkers actually ran rather than which were
   available. Counted here on the cloned repository, 24 Dec.
2. **Write `GilbreathStatements.lean`** — statements only, importing only Mathlib, one screen,
   byte-stable — with a committed `pp.all` elaboration dump and a short statement-audit table in
   the style of Eto's Table 7, verdict per statement *after tracing all definitions*. This is the
   artifact a third party reads, and the one that would expose a truncation-flavoured statement
   at a glance.
3. **Make non-vacuity a gate**, not a note: fail when a theorem's hypotheses include a
   hypothesis-bearing structure with no witness in the project, and close note 21's open hole for
   the geometric form.
4. **Widen the scan and report reachability**: add `opaque`, `maxHeartbeats`, `admit`,
   `native_decide`, `implemented_by`, `extern`, `unsafe`, and for each hit say whether it is
   reachable from the headline theorems.
5. Leave `lake comparator` alone until note 04's Prover loop means the proof body is written by
   something that did not write the statement. For self-authored proofs, `lake check` plus
   ceremony is the honest version; Comparator's own documentation warns that definition holes are
   gameable and "must always be checked with an additional (potentially human) verifier".

This note supersedes nothing. It extends [note 04](04-proof-loop-prover-plan.md), which already
plans the `--all` axiom scan and the signature freeze: those answer stability and axiom hygiene,
and items 2 to 4 above answer faithfulness and non-vacuity, which are different questions.
