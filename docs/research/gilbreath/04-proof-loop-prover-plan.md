# Lean proof loop and Prover agent plan

Dec 19, 2026 · Exported from the [working doc](https://claude.ai/artifact/YM2k1qCYUtKQXXJJUf58qK). See the [index](README.md) for status and caveats.

Build the loop as one new Prover agent plus two new Lean checks (a whole-project axiom scan and a signature freeze), and pilot it on a new Gilbreath module that proves the triangle’s structure and a finite check, not the open conjecture. No RunPod, LoRA or GPU work. Nothing changes in the repo until this plan is approved.

## Where the summary and the repo differ

The summary’s direction holds, but several of its premises do not match the repo as of commit ef7e217.

| Summary says | What the repo has | Effect on the plan |
| --- | --- | --- |
| Pick a high-friction module in `proofs/` with open proofs | No `sorry`, `admit` or custom `axiom` anywhere in `proofs/Tessella`, `Tools` or `Tests` | The pilot has to be new proof work, not a repair of existing gaps |
| `Author` writes theorem statements | `.github/agents/Author.agent.md` authors one chapter: prose, instrument, proof boundary. It does not own Lean statements today | Author gets a short handoff rule; statements are frozen by a check, not by a role |
| Run `#print axioms` | CI already runs a compiled audit, `lake -d proofs exe check_headline_axioms`, allowing only `propext`, `Classical.choice`, `Quot.sound` | Extend that tool instead of adding `#print axioms` |
| The axiom audit covers proofs | It covers only the 561 entries in `Tessella/Proofs/Ledger.lean`. Theorems cited in `tiling-proof-tiers.ts` and chapter `leanLinks` are not audited unless they are also in the ledger | Real gap: add a whole-project scan |
| Wire into `proof-ledger.ts` | It is a read-only parser of JSON generated from `Ledger.lean` | The source of truth to edit is `Ledger.lean`, not the TS file |
| Wire into `tiling-proof-tiers.ts` | UI evidence for tilings. Its test checks only that each cited file is published, not that the theorem name exists | Small gap: resolve names like the `leanLinks` test does |
| Artifact fingerprints guard proofs | `scripts/artifact-fingerprint.mjs` hashes inputs and outputs of generated artifacts for freshness. It cannot see a proof regression | No change needed for the loop |
| No signature freeze exists | Correct, nothing hashes declaration types | New check |
| Lean tooling for the model | `.mcp.json` already configures `lean-lsp-mcp` (path set for the devcontainer, `/workspaces/Tessella/proofs`) | Prover uses it for goal states and diagnostics |
| Agent commits its fixes | `AGENTS.md` forbids any Git write without per-call approval | The loop edits files and stops; it never commits |
| Gilbreath Lean pilot | Not in the repo. Only `meteors.py` (Python, scipy) in the project files | New module; `meteors.py` can only be an oracle, since figure values must come from Lean |

One more point: `native_decide` would add the axiom `Lean.ofReduceBool`, which the existing audit already rejects. Large finite checks must go through kernel `decide` or committed certificates, as the periodic symmetry witnesses do.

## The proof loop

The model drafts and repairs; Lean’s kernel decides. A run targets one module and a fixed list of declarations whose statements are frozen before the run starts.

1. **Freeze.** Record the type hash of every target declaration with the new `check_signatures` tool. A run that changes any frozen hash fails, whatever else it did.
2. **Draft.** Write the proof skeleton as `have` steps with `sorry` bodies, checked through `lean-lsp-mcp` so each open goal is visible.
3. **Repair.** Fill one goal at a time. After each round run `timeout 900 nice -n 10 lake -d proofs build <Module>` and read the errors.
4. **Adversarial check.** After 2 failed rounds on one goal, stop proving and test the statement: evaluate it on small instances with `#eval`/`decide`, and try the hypotheses weakened one at a time. A counterexample ends the run as a spec bug.
5. **Stop or escalate.** At most 5 repair rounds per goal and 20 per run. On the limit, leave the file without `sorry`, revert to the last building state, and write a failure report: the goal state, what was tried, and any suspected spec problem.
6. **Audit.** A run is done only when `lake -d proofs build`, `check_headline_axioms --all` and `check_signatures` all pass, and the module has no `sorry`.

The invariants from the summary map to steps 1 (signature freeze), 6 (kernel and axiom audit) and 3 and 5 (bounded timeouts and retries). The limits above are starting values to tune after the pilot.

## Agents

Add one agent, `Prover`, next to Author in `.github/agents/`, in the same frontmatter format. Author changes by one paragraph.

**Prover (`.github/agents/Prover.agent.md`)**

- Input: a module and a list of declarations whose statements are already frozen.
- May edit: proof bodies and new helper lemmas in `proofs/Tessella/Proofs/**` and `proofs/Tests/**`, plus its own entries in `proofs/frozen-signatures.json` only when told to add a new target.
- May not edit: any frozen statement, `Tessella/Exact/**` definitions that an emitter reads, `Ledger.lean` tiers, `app/`, `native/`, `scripts/`, CI, or anything under `app/src/gpu/`.
- Follows the loop above, with its round limits and the adversarial step.
- Never commits, pushes or runs a Git write, per `AGENTS.md`.
- Ends with a report: what was proved, `lake` and audit output, and any escalation.

**Author (one added paragraph)**

When a chapter’s claim needs a new theorem, Author writes the Lean statement, gets it approved with the pitch, adds it to the frozen list, and hands the proof to Prover. Author still writes the proof boundary, and cites the theorem only after Prover’s run passes the audit.

## Verification rails

CI’s `lean` job already builds the proofs, runs the headline audit and runs `lake test`. Three additions close the gaps an AI edit could slip through.

| Check | Today | Change |
| --- | --- | --- |
| Kernel build | `lake -d proofs build` via `ensure:lean-artifacts` | None |
| Axiom audit | `check_headline_axioms`: 561 ledger theorems, standard axioms only | Add `--all`: scan every theorem in the default-target modules for `sorryAx` and non-standard axioms, sharing the existing visited set. Run it in CI |
| Signature freeze | None | New `check_signatures` exe and committed `proofs/frozen-signatures.json` (declaration → type hash). Seeded with every ledger entry, so every headline statement is frozen from day one. CI fails on drift; updating the file is a reviewed change |
| Tier evidence | `lean-source.test.ts` checks each cited file is published | Also resolve each theorem name in the published declarations, as `lean-links.native.test.ts` does for chapters |
| Generated artifacts | Fingerprint freshness checks | None |
| `app/src/gpu/`, `native/` | Deterministic tests and benchmarks | None in CI; kept out of Prover’s scope by its agent file |

Both new tools sit in `proofs/Tools/` and get `lean_exe` entries in `lakefile.toml`, next to `check_headline_axioms`.

## Pilot: the Gilbreath triangle

Pilot on a new Gilbreath module. It is isolated from every existing headline theorem, it exercises all three invariants, and its statements invite real adversarial checks. Gilbreath’s conjecture itself is open, so the module proves the triangle’s structure and a finite check, and says so.

**Files**

- `proofs/Tessella/Exact/NumberTheory/Gilbreath.lean`: Mathlib-free definitions (the absolute-difference row and the k-th row of a list), picked up by the existing `Tessella.Exact.+` glob.
- `proofs/Tessella/Proofs/NumberTheory/Gilbreath.lean`: the theorems, in a new `Tessella.Proofs.NumberTheory` library added to `defaultTargets`.
- `proofs/Tests/Gilbreath.lean`: `#guard` evaluations and the adversarial fixtures.

**Frozen statements (Author writes these; Prover proves them)**

1. Parity: if row 1 starts with an odd entry and every other entry is even, every later row has the same shape. For primes this is the even-entries fact `meteors.py` assumes.
2. Settling: if a row is 1 followed only by 0s and 2s, the next row is too, so every later row is. This is the stopping rule `meteors.py` uses at row 147.
3. Finite check: for the first N primes, every row of the triangle starts with 1. N starts at 100 and grows while the kernel check stays under about 60 s, using `decide` or a committed certificate, never `native_decide`.

All three go into `Ledger.lean` as `exactModel` entries and into `frozen-signatures.json`.

**Adversarial checks**

- The sequence 2, 3, 11 breaks the wall at row 2 (rows 1, 8 then 7), showing statement 3 depends on the primes and not only on oddness.
- The sequence 2, 3, 4 breaks the parity shape, showing statement 1 needs its hypothesis.
- `meteors.py` serves only as an outside oracle for the finite check; it is not a source for any shipped value.

No chapter or figure is part of the pilot. A later Gilbreath chapter would go through Author, with its figure data emitted from Lean per `AGENTS.md`.

## Order of work

Three pull requests, each reviewable alone. The rails land first so the pilot runs under them.

1. **Rails:** `check_signatures` with `frozen-signatures.json` seeded from the ledger, `check_headline_axioms --all`, both wired into the `lean` CI job, and the tier-evidence name test.
2. **Agents:** `Prover.agent.md` and the Author handoff paragraph.
3. **Pilot:** the Gilbreath statements and tests first, then a Prover run under the loop, with its report attached to the PR.

## Open questions

- [ ] Pilot choice: Gilbreath (above), or the √2 lowest-terms parity argument that `proofs/README.md` lists as not proved. The √2 proof is on the current main track (Numbers on the Line) but is small and Mathlib-friendly, so it tests the loop less.
- [ ] Which runtime drives Prover. The `.github/agents/` format is read by GitHub Copilot; Claude Code reads `.claude/agents/`. Keep one source file and mirror it, or pick one runtime.
- [ ] Git writes. `AGENTS.md` requires per-call approval for every commit and push. These PRs need an explicit go-ahead in the thread for committing and pushing to a `claude/` branch.
