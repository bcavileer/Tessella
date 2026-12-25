# Cockpit

*Proposal. Nothing here is built.*

A research harness for directing work from a phone or tablet: read chapters and
instruments, review what an agent changed, and run the verification gates,
without an IDE. It is not part of the site and not part of the roadmap's current
focus (see [ROADMAP.md](ROADMAP.md)); it is the environment the work runs in,
beside the proofs in [`proofs/`](../proofs/), the computation in
[`workloads/`](../workloads/) and the findings in
[`docs/research/`](research/).

Read [ARCHITECTURE.md](ARCHITECTURE.md) for the site itself and
[DEVELOPMENT.md](DEVELOPMENT.md) for the commands this would wrap.

## Shape

Three layers, each owned by the user:

- **One private PWA.** Offline-capable, no app store, no IDE chrome: Tessella's
  reading and instrument experience plus a thumb-first review surface for claim
  cards, verification state and shard rollups.
- **A control plane.** Authentication, reverse proxy, session and reboot
  lifecycle, worktree leases, verification gates. Strictly separate from agent
  runtime.
- **An agent workspace.** On-demand compute running CLI agents, Lean 4 with its
  language server and Mathlib, Wasm/WGSL builds, and sharded batch workloads off
  the interactive path.

What makes this worth building rather than using a cloud IDE: on a phone, file
trees and editor chrome consume the screen that should hold the mathematics, and
a chat thread loses provenance the moment a branch, a research note or a theorem
moves.

### Surfaces

Inherit the site's tokens — Newsreader, Instrument Sans, IBM Plex Mono, hairline
rules, flat surfaces, no glow or gradients (see [BRAND.md](BRAND.md)). Reading
and review on warm paper; live WebGPU figures and active verification state on
dark slate. Cards carry theorem and module identifiers, axiom and fingerprint
state, shard counts and one row of actions — no prose.

Phone: single column, a slim verification strip, a four-item bottom bar, 44–48 px
targets. Tablet: two panes, reader or instrument beside the review queue, state
in URL fragments so a resize or reload keeps its place. An embedded instrument
preview is served same-origin under `frame-ancestors 'self'`, and tears down its
WebGPU or WebGL2 context on unmount.

### Short loop

Four slots update without a page reload: verification state over SSE; the
instrument viewport by isolated mount or same-origin frame; prose and claim
bodies by HMR or a JSON delta; the card queue as a virtualized list. One stable
hostname per worktree, with identity decoupled from compute, so a bookmarked URL
survives a node hibernating and waking.

## What the gates actually are

The names matter, because a gate wired to the wrong one fails or passes for the
wrong reason. There is **no** `check-headline-axioms.sh` and no
`check-exact-float-boundary` script. What exists:

| Gate | Command | Notes |
|---|---|---|
| Build | `lake -d proofs build` | From the repository root; other Lake commands run from `proofs/` or take `-d proofs` |
| Axiom and boundary audit | `lake -d proofs exe check_headline_axioms` | **One executable, three sections**: the Exact Float and Mathlib boundary, the research-module audit, and the headline audit. Not a separate float check. Invoked from `.github/workflows/ci.yml` and `scripts/test-all.mjs` |
| Float boundary executable | `lake -d proofs exe check_float_boundary` | A distinct target, which is why the pair reads as three gates when it is two |
| Targeted tests | `npm test -- --bail=1 <file>` | See the test workflow in [DEVELOPMENT.md](DEVELOPMENT.md) |
| Figure fingerprints | `npm run build:figures` | Generated artifacts are fingerprinted; a stale fingerprint is a gate failure |

### The external replay, and its two traps

`lake -d proofs exe check_headline_axioms` is a **self-audit**: it runs inside
the environment it audits. The stronger check is replaying an inert export
through independently written kernels, which the pinned toolchain already ships.
A gate should offer it, and must know two things first.

**It needs a writable `/run`.** The plain invocation fails at once with
`bwrap: Can't mkdir /run/user: Read-only file system`, and `XDG_RUNTIME_DIR`
does not help. Wrap it:

```sh
unshare -rm --propagation private bash -c '
  mount -t tmpfs tmpfs /run && mkdir -p /run/user/1000 &&
  export PATH="$(dirname "$(elan which lean)"):$PATH" &&
  cd proofs && lake check --paranoid --json --from-export <export>'
```

**It must check an export of the proof libraries, not of the default targets.**
`defaultTargets` includes the executable `check_float_boundary`, whose root
reaches `import Lean`, so a project-wide export carries Lean's elaborator — which
uses `sorryAx`, as do Mathlib's own tactic files. Five of the six kernels then
reject an axiom that is *present* but unreachable from any theorem, and because
Lake passes them `--silent` they fail with no diagnostic at all. Export one proof
module instead; it carries its chain.

Measured figures, so a gate can budget: `lake env leanexport <Module>` takes
about 2 min and **2.7 GB**, an export being the whole environment; the five-kernel
replay then takes about **33 min**. A project-wide run that fails spuriously
takes **56 min** to tell you nothing.
[Note 25](research/gilbreath/25-verification-architecture.md) has the full run.

## Proof tiers

Every claim card and chapter proof boundary shows one tier, as icon and text,
never colour alone. The first tier splits, and the split is the point:

1. **Exact model, self-audited.** A machine-checked Lean theorem over
   `Float`-free exact geometry: standard axioms only (`propext`,
   `Classical.choice`, `Quot.sound`), no `sorry`, `admit` or `native_decide`.
   This is what `check_headline_axioms` establishes.
2. **Exact model, externally replayed.** The same, re-derived from an inert
   export by kernels written independently of Lean's own, two of which carry a
   formal proof relative to set theory that they cannot accept a false proof.
   A strictly stronger claim, and a different badge.
3. **Runtime correspondence.** A Lean theorem proving a shipped `Float`
   generator or export matches a stated computation. Does not imply viewport
   completeness.
4. **Viewport verified.** The visible patch is a complete, gap-free,
   overlap-free cover of the viewport. Currently unproved: the TypeScript
   planner and Float pruning are outside Lean.

Research scratchpads such as [`docs/research/gilbreath/`](research/gilbreath/)
stay quarantined from publication chapters until promoted through a gate.

## Agent-driven proof search

Partial-write lanes keep parallel agents off each other's files: one for
statements, specifications and research notes; one owning a single `.lean`
module or theorem block; one owning a single instrument component or `.wgsl`
module; one running the gates and stamping the card. Worktree leases make the
ownership real rather than advisory.

Wrap only helper lemmas, proof bodies and searchable constants in edit markers,
so an agent cannot weaken a target statement. For an autoformalized conjecture,
require small proved test lemmas checking the initial terms against the formal
definition before any long proof loop. Treat `sorry`-free, standard-axiom
compilation plus fingerprint checks as the final arbiter, not a review loop: a
reviewer agent can exhibit a pleasing bias, and compilation cannot.

### Report reachability, not presence

Two findings make this concrete rather than a slogan.

`collectDeclAxioms` in
[`CheckHeadlineAxioms.lean`](../proofs/Tools/CheckHeadlineAxioms.lean) already
walks the full transitive closure of used constants and keeps a `visited` set,
then **discards it** and returns only the axiom hits. Carrying reachability into
the verification stream therefore costs nothing but returning that set. A stream
of `{ sorryDelta, axiomStatus }` is a presence model, and presence either cries
wolf or misses the one that matters — the spurious failure above is presence
crying wolf at a clean tree.

And a gate must report **which checkers ran**, not which were available. In
`openai/math`'s own Lean tree, 450 of 462 comparator challenge configurations set
`"enable_nanoda": false`; two enable it. A reader sees that only by opening the
JSON. "Checked by Comparator" and "checked by every bundled kernel" are different
claims.

### The defect class the gates do not catch

Hidden `sorry`s and invented lemma names are real failure modes, and compilation
catches both. **Vacuity does not fail any of these checks.** A theorem whose
hypotheses no object satisfies compiles cleanly, uses standard axioms only, and
means nothing. That is why
[note 21](research/gilbreath/21-non-vacuity.md) exists and why
`sharp_uniform_hypotheses_satisfiable_two` had to be written: an explicit witness
is the only evidence, and producing one is work no checker will do.

A card asserting an existence or a conditional statement needs a non-vacuity
field that a gate can refuse to stamp — either a witness, or a named reason the
hypothesis is known to be satisfiable.

## Build order

1. **The gates, correctly named**, with the external replay available and its two
   traps encoded. This is the part that stores judgement which would otherwise
   be re-derived.
2. **The tier badges**, with self-audited and externally replayed distinguished,
   and a non-vacuity field on conditional claims.
3. **One origin with a verification stream**, then claim cards, then shard
   rollups, then promotion into chapters.

Steps 1 and 2 are worth building before anything else, and neither needs the
three-layer deployment. Hold the rest until something concretely blocks: the
verification result above came from a binary already in the pinned toolchain,
and the research failures it was meant to catch were failures of intake and
discipline, which no amount of infrastructure fixes.

## Unverified in the source proposal

Three external sources were cited for the proof-search patterns above —
LeanExplore, and arXiv preprints numbered 2605.06651 and 2605.22763v2 for the
multi-agent and compiler-loop patterns. **None has been checked.** The
mechanisms are described here on their merits, not on their authority; verify
the identifiers against the primary sources before citing them anywhere.
