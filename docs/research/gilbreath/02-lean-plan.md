# Lean plan for the Gilbreath pilot

Dec 19, 2026 · Exported from the [working doc](https://claude.ai/artifact/J2U5YL5GNyQEFdj6iMFbP8). See the [index](README.md) for status and caveats.

The Lean side is one Std-only exact module, one Mathlib proof module with six headline theorems, one emitter writing three tables, and runtime tests, wired exactly like Numbers on the Line. It companions the [book proposal](01-book-proposal.md). Nothing is built yet.

## Files

Five new Lean files, each next to its Numbers on the Line counterpart.

| File | Library | Holds | Mathlib? |
| --- | --- | --- | --- |
| `proofs/Tessella/Exact/Gilbreath.lean` | `Tessella.Exact` | Definitions the figures and proofs share | No (Std only, Float-free; enforced by `check_float_boundary`) |
| `proofs/Tessella/Proofs/Core/Gilbreath.lean` | `Tessella.Proofs.Core` | The six headline theorems | Yes |
| `proofs/Tools/EmitGilbreath.lean` | `Tools`, exe `emit_gilbreath` | Writes the three JSON tables | No |
| `proofs/Tests/Gilbreath.lean` | `Tests` | `decide` examples and runtime checks | No |
| `proofs/Tessella/Proofs/Ledger.lean` (edit) | `Tessella.Proofs.Ledger` | Six new `exactModel` entries | — |

## Definitions

The exact model is about any list of natural numbers, not only primes. The theorems are about the difference rule, and the primes enter only as the first row.

```lean
namespace Tessella.Exact.Gilbreath

def absDiff (a b : Nat) : Nat := if a ≤ b then b - a else a - b
def diffRow (l : List Nat) : List Nat := List.zipWith absDiff l l.tail
def row (l : List Nat) : Nat → List Nat
  | 0 => l
  | k + 1 => diffRow (row l k)

-- primes: a reference test and a fast generator
def isPrimeB (n : Nat) : Bool := 2 ≤ n && (List.range' 2 (n.sqrt - 1)).all (n % · != 0)
def sieve (n : Nat) : Array Nat      -- Eratosthenes over Array Bool, primes ≤ n
def firstPrimes (count : Nat) : Array Nat

-- figure readings
def triangle (count rows : Nat) : List (List Nat)
def window (primes : Array Nat) (column rows width : Nat) : List (List Nat)
def rowStats (r : List Nat) : Nat × Option Nat   -- (largest entry after the head, first column > 2)
def wallCertificate (l : List Nat) (depth : Nat) : Bool
```

Notes:

- `absDiff` is written out because `Nat.dist` lives in Mathlib.
- `sieve` uses `Array Bool` for speed (a sieve up to 15.5 million runs in seconds compiled). `isPrimeB` is the slow, easy-to-prove reference: trial division up to the square root. `Nat.sqrt` is in core; if it is not available at this toolchain, write a bounded loop instead.
- Constants sit at the top, as in `NumberLine.lean`: `trianglePrimes := 200`, `meteorColumn := 325851` (the index of 4,652,353), `meteorRows := 160`, `meteorWidth := 320`, `millionPrimes := 1_000_000`, `wallDepth := 147`.

## Theorems

Each headline theorem’s statement is a chapter’s claim, which is the Author guide’s bar for adding one. All six are list inductions about the Exact definitions in `Tessella.Proofs.Gilbreath`, and all go in the ledger as `exactModel`.

| Theorem | Statement in words | Chapter | Effort |
| --- | --- | --- | --- |
| `row_parity` | If the first entry is even and the rest are odd, then in every later row the first entry is odd and the rest are even | Why everything after the first entry is even | Small |
| `primes_row_parity` | The same, for the first n primes, taken as `Nat.nth Nat.Prime` (uses Mathlib’s `Nat.Prime.odd_of_ne_two`) | Same | Small |
| `row_le` | If every entry is at most M, every entry of every later row is at most M | Rows never grow | Small |
| `wall_persists` | If a row is 1 followed by j entries from {0, 2}, the next row is 1 followed by j − 1 entries from {0, 2} | A wall of ones and twos | Medium (index bookkeeping) |
| `gilbreath_of_wall` | If row r is 1 followed only by entries from {0, 2}, every later row starts with 1 | A wall of ones and twos; Meteors | Small, given `wall_persists` |
| `twoValued_xor` | For d > 0 and a, b in {0, d}, the difference is d when exactly one of them is d, and 0 otherwise (rule 90 for any d, d = 2 being the wall case) | Below the wall | Small |

One supporting lemma, not in the ledger: `isPrimeB_iff : isPrimeB n = true ↔ Nat.Prime n`, via Mathlib’s `Nat.prime_def_le_sqrt`. It ties the fast test used in the emitter’s checks to Mathlib’s primes.

Deliberately not attempted: the conjecture itself, Pascal-mod-2 / Lucas for the single-entry rule 90 pattern (the figure shows it from emitted data instead), and a correctness proof of the `Array` sieve (see the open choices).

## The first-million-primes check

Gilbreath’s pattern for the first million primes splits into a theorem and a small computed certificate, the same route Odlyzko used. A full million-row triangle would be about 5 × 10^11 entries, so computing it outright is out of reach. With the certificate it never has to be built.

1. **Computed:** rows 1 to 147 over the first million primes all start with 1, and row 147 is 1 followed by 999,852 entries, every one 0 or 2. I confirmed both in a Python run today. In Lean this is `wallCertificate (firstPrimes 1_000_000) 147`, about 1.5 × 10^8 subtractions, seconds when compiled.
2. **Proved:** `gilbreath_of_wall` carries the leading 1 from row 147 down through every remaining row.

The chapter can then say: the leading 1 for rows 1 to 147 is computed, and every later row follows from a proved theorem. The certificate stays an evaluation, run by the emitter and the test suite. It is not a kernel-checked theorem, because `decide` cannot reach that size and `native_decide` would add an axiom the headline audit rejects. The proof boundary says exactly that.

This also removes the “ignoring the right edge” caveat in the proposal. Row 147 is clean all the way across.

## Emitter, data files, tests and wiring

**Emitter.** `emit_gilbreath <dir>` follows `EmitNumberLine.lean` (one compact JSON row per line) and writes:

| File | Contents | Size |
| --- | --- | --- |
| `gilbreath-triangle.json` | Every row over the first 200 primes, plus each entry’s parity | About 20,000 numbers |
| `gilbreath-meteor.json` | A 160-row by 320-column window starting a little left of the gap of 154 after 4,652,353 | About 51,000 numbers |
| `gilbreath-depth.json` | For rows 1 to 160 over the first million primes: the largest entry after the head, the first column above 2, and whether the row is a full wall | 160 rows |

It also runs the wall certificate and fails the build if it does not hold.

**Tests** (`proofs/Tests/Gilbreath.lean`, called from `Tests/Main.lean`):

- `decide` examples: `row` over 2, 3, 5, 7, 11, 13 matches the paper’s worked array, and `diffRow [2, 3, 7, 8]` gives 1, 4, 1, and its second row starts with 3, not 1 (the chapter 1 near miss).
- Runtime: `sieve` agrees with `isPrimeB` up to 10^5; `firstPrimes 1_000_000` ends at 15,485,863; the 154 gap sits at index 325,851; the wall certificate holds at depth 147.

**Wiring:**

- `proofs/lakefile.toml`: add `[[lean_exe]] emit_gilbreath`.
- `scripts/build-figure-data.mjs`: run `emit_gilbreath` into the same staging folder after `emit_number_line`.
- `scripts/artifact-fingerprint.mjs`: add the two Lean files to `figures.inputs` and the three JSON names to `requiredFigureFiles`.
- `Ledger.lean`: the six entries. `npm run build:ledger` and `build:lean-source` regenerate the proofs page and the published source list.
- The book’s `leanRoots`: `Tessella/Exact/Gilbreath.lean` and `Tessella/Proofs/Core/Gilbreath.lean`.
- TypeScript loaders (`data.ts` per instrument, using `parseFigureData`) belong to the chapter work, not this plan.

## Order of work and open choices

Each step builds and passes on its own, so it can land as its own commit.

1. **Exact module and tests.** Definitions, constants, `decide` examples, runtime checks. Confirms the numbers above in Lean and the Float/Mathlib gate.
2. **Easy theorems.** `row_le`, `twoValued_xor`, `row_parity`, then `isPrimeB_iff` and `primes_row_parity`.
3. **The wall.** `wall_persists`, then `gilbreath_of_wall`. This is the one step that may need a day of index fiddling; stating it with `List.getElem` and a length hypothesis keeps it manageable.
4. **Emitter and wiring.** `emit_gilbreath`, the build script, fingerprint inputs, the ledger entries; then `npm run build:figures`, `lake -d proofs build`, `lake -d proofs test` and the headline axiom check.
5. **Hand-off to chapters.** Each chapter still goes through the Author guide’s pitch and approval before any TypeScript.

Open choices:

- **Sieve correctness.** Plan: the `Array` sieve is trusted for speed and checked against `isPrimeB` by test. A proof that `firstPrimes n` equals the first n values of `Nat.nth Nat.Prime` would make the emitted tables a proved link to the real primes, but imperative array code is the costliest proof here. I’d leave it out of the pilot and say so in the proof boundary.
- **Meteor window position.** The window is fixed around the largest gap below 15.5 million. A second, smaller meteor (say the first gap above 50) might read better on a phone; easy to add later as another window.
- **Generalizing the wall.** The paper’s deterministic criterion uses {0, d} blocks for any d. `twoValued_xor` covers the rule; a general `{0, d}` wall lemma is not needed for the pilot.

## Beyond the pilot: a research track toward cellular automata

After the pilot, the Lean work moves from re-proving the video’s facts to the questions Chase, Hunter and Tao ([arXiv 2607.08712](https://arxiv.org/abs/2607.08712)) leave open, and ends in a general cellular-automaton layer the planned Dynamics book can reuse. The UI waits until this Lean work is done. Each phase has its own exit test.

| Phase | Lean work | Needs | Exit test |
| --- | --- | --- | --- |
| A · Deterministic criterion | Formalize the paper’s Theorem 1.6: with small initial values, no long zero block and no long shallow {0, d} block, the bottom entry is 0 or 1. Build up from the pilot’s wall lemma through the paper’s lemmas on nested triangles and pigeonholing. New module `Proofs/Core/Gilbreath/Criterion.lean`. | Pilot | Theorem 1.6 proved with the paper’s constants, or weaker explicit ones, recorded in the ledger |
| B · Measuring the obstructions | Exact definitions of the longest zero block and longest {0, d} block at each depth, plus an emitter that reports them for the first million primes against the bounds Phase A needs. Zero blocks in the first row are runs of consecutive primes in arithmetic progression (longest known: 10 primes), so this links to a studied problem. | Phase A’s statement (not its proof) | A table showing, depth by depth, how far the real primes sit from the criterion’s hypotheses |
| C · Exact constants | Compute the continuous model’s c₄, c₅, … exactly as rationals: each is an integral of a piecewise-linear function over a simplex, done by exact polytope decomposition in `Tessella.Exact`. Check against the paper’s c₂ = 7/9 and c₃ = 227/288 first. | Nothing; can start any time | New exact values, and a test of the paper’s guess that c\_i decays like 1/i |
| D · Growth threshold | The random-model threshold. With independent gaps of size up to δn the pattern holds almost surely; at 2^(n+1) it fails almost surely (the paper’s Remark 4.5). Formalize the deterministic core of that remark, then look for sharper bounds that lower the failure threshold. | Pilot | The piece-count lemma proved; any improvement on 2^(n+1) stated precisely |
| E · Cellular-automaton layer | A general one-dimensional CA module: local rule, shift commuting, iteration, invariant subshifts, and blocking words. Gilbreath’s rule is the first instance. Restricted to entries 0 to D (invariant by `row_le`), it is a finite-alphabet CA, and `twoValued_xor` identifies its {0, d} part with rule 90. | Pilot; A helps | Gilbreath and rule 90 both stated as instances; the definitions are usable on a tiling graph later |

A and B carry the main argument: “here is exactly what would have to go wrong, and how far the primes are from it.” C and D can run alongside them.

**Hand-off to the Dynamics book.** The roadmap’s planned *Cellular Automata on Tilings* volume lists formal CA local rules and Kůrka blocking words as Lean targets. Phase E is meant to be that foundation, built first on the simplest case, a one-dimensional line, before the tiling graph exists. Two precise points for that work:

- **Infinite alphabet.** Gilbreath’s rule acts on all natural numbers, and Kůrka’s classification is for finite alphabets. Non-growth fixes this: any start with entries at most D stays in {0, …, D}.
- **The wall vs a blocking word.** The pilot’s wall shrinks by one column per row, so it is a finite-time shield, not a blocking word in Kůrka’s sense. On the invariant set “1 followed only by 0s and 2s” the left column stays 1 forever, which is the kind of statement a blocking-word theory makes. Relating the two exactly is part of Phase E, not something to assume.

## Phase breakdown

Lemma numbers below are the paper’s. Each phase lists its modules, its steps in proof order, and the hardest step.

### Shared foundation: the array, blocks and towers

Everything after the pilot works on the infinite array as a function, like the paper does, instead of on lists. A bridge lemma connects the two.

- **Module:** `Proofs/Core/Gilbreath/Array.lean`.
- **Definitions:** `val (a : ℕ → ℕ) : ℕ → ℕ → ℕ` with `val a 0 j = a j` and `val a (i+1) j = absDiff (val a i j) (val a i (j+1))`; locations, left and right positions, blocks (depth, left end, length), parent and child, triangles, trapezoids, backwards light cones, “A-valued” and “attains”.
- **Bridge:** `(row l i)[j] = val (fun n => l.getD n 0) i j` inside the triangle, so the pilot’s theorems and figures carry over.
- **Steps:**
  1. Inheritance (3.7): ℕ, {0, …, d} and {0, d} are closed under the difference, so values stay in them below.
  2. Parentage (3.8): a {0, d} block that attains d has a parent that is {0, d}, or {a, a + d}, or attains something ≥ 2d.
  3. Parity formula (3.10): an entry is the binomial sum of the entries above it, mod 2 (Pascal’s rule, using Mathlib’s `Nat.choose`).
  4. Separation (3.11): changing one top entry by 1 changes the bottom entry by exactly 1.
  5. Towers (3.12–3.14): an entry above 1 sits at the bottom of a chain of {0, d} triangles with increasing d, and every tower meets the ray below any top-row point.
- **Hardest step:** the shadow lemma (3.14). The paper argues with a picture: a path disconnecting two regions. In Lean it is a discrete intermediate-value argument: each step up the tower moves either the left position up by one or the right position down by one, so the path must cross the target position. That is short once phrased this way.

### Phase A: the deterministic criterion (Theorem 1.6)

- **Module:** `Proofs/Core/Gilbreath/Criterion.lean`, stated with the paper’s hypotheses (1.6)–(1.8) as explicit inequalities on natural numbers.
- **Steps, in the paper’s order:**
  1. Coarse monotonicity (5.1 → 5.2): a large value deep down forces a value at least as large near every point above it, within 2^M(L + 1/2) columns. Induction on depth.
  2. Locating a large triangle (5.3): pigeonhole over the scales m = 1, …, M finds a triangle whose bottom value lies between 2^(M−m) and 2^(M−m+1).
  3. Good blocks (5.4–5.5): maximal {0, d} blocks; coarse disjointness and parentage.
  4. Strict upward monotonicity (5.7) and “blocks are small or huge” (5.8).
  5. Assembly: a tower inside that triangle, then pigeonhole, gives the long shallow {0, d} block.
- **Hardest step:** 5.7–5.8, where the geometry and the constants interact most.
- **Size:** sections 3 and 5 are about 15 pages. My guess is several thousand lines of Lean.
- **Side benefit:** this is a July 2026 preprint, and formalizing it checks it. One spot already needs care: hypothesis (1.8) is written as R₀ ≥ 100L·8^M but mentions “a sufficiently large absolute constant C₁” that the formula doesn’t use. Lean will force a precise choice.
- **Optional A6, the random-model theorem (1.3):** Lemma 4.3 (unlikely towers, via separation and independence), 4.4 (counting towers), then a union bound and Borel–Cantelli from Mathlib’s probability library. This only makes sense after A1–A5.

### Phase B: measuring the obstructions

- **Exact definitions:** for each depth up to some limit, the longest block of zeros and, for each d, the longest {0, d} block, with its position. The emitter writes them for the first million primes.
- **Arithmetic link:** a block of L zeros in the first row means L + 1 equal gaps in a row, that is L + 2 consecutive primes in arithmetic progression (longest known: 10 primes).
- **An honest expectation:** with gaps up to about 154, the criterion needs M ≈ 7, and (1.8) then asks for R₀ ≥ 100L·8⁷, about 2 × 10⁸·L. Rows that deep need far more than a million primes. So at this scale the criterion is vacuous. My rough estimate is that its constants bite only well beyond Odlyzko’s 3.34 × 10^11. Phase B therefore reports the obstruction statistics and how they grow with N, compared with what the criterion needs, not a pass or fail. If Phase A finds better constants, B shows how much they help.

### Phase C: exact constants

- **Method:** c\_i = (i + 1) · average of the depth-i entry, with the top row uniform on a simplex. The entry is piecewise linear, and its pieces are cut out by the signs of the nested differences. Split the simplex by those signs into rational polytopes, then integrate the linear piece exactly on each (volume × value at the centroid). At most 2^(i(i+1)/2) sign patterns arise, most of them empty: about a thousand cells for c₄, but potentially millions for c₆, so pruning empty cells early matters.
- **Order:** a Python prototype with exact fractions to reproduce 7/9 and 227/288; then the Lean version in `Tessella.Exact` with `Rat`, so any values that go into a figure come from Lean, as the repo requires.
- **Optional:** formalize the lower bound Σc\_i ≥ log(n + e) (Theorem 1.4: triangle inequality plus Jensen). Short on paper, but it needs Mathlib’s exponential distributions and expectations.
- **Result:** each new exact value is an evaluation, not a theorem, and is stated that way.

### Phase D: the growth threshold

- **D1, Lean:** the deterministic core of Remark 4.5. With a₁, …, a\_(n−1) fixed, the bottom entry is a piecewise-linear function of a\_n with at most 2^(n−1) pieces, none constant. So at most 2^n values of a\_n make it 0 or 1.
- **D2, research:** that bound is worst case. A typical prefix probably gives far fewer pieces, and a bound like that would lower the failure threshold below 2^(n+1). The paper ties this to the poorly understood c\_i, so C and D inform each other.
- **Why random models:** deterministic sequences that break the pattern are easy (all-even entries break it at any growth rate), so the open question is about random models, not single counterexamples.

### Phase E: the cellular-automaton layer

- **E1, general module** `Proofs/Dynamics/CellularAutomaton.lean` (a new `Tessella.Proofs.Dynamics` library): local rules, one- and two-sided global maps, shift commutation, continuity in the product topology (the easy direction of Curtis–Hedlund–Lyndon), invariant subshifts.
- **E2, instances:** the Gilbreath rule on {0, …, D} (finite by `row_le`) and rule 90 on {0, 1}.
- **E3, two conjugacy theorems:** on {0, d}-valued sequences the Gilbreath map *is* rule 90, by `twoValued_xor`; and taking every entry mod 2 is a factor map from the Gilbreath map onto rule 90, by the parity formula. Sierpinski’s triangle from a single 1 follows from Pascal mod 2.
- **E4, Kůrka’s notions:** equicontinuity points and blocking words for one-sided CAs; then the precise relation between the pilot’s shrinking wall and the invariant set “1 followed by 0s and 2s”.
- **Hand-off:** E1 and E4 are written over a neighbourhood structure general enough to replace the line with a tiling graph later, which is what the Dynamics book needs.

### Suggested order

1. Pilot.
2. Shared foundation, then E1–E3. These are short, and they connect to the Dynamics book early.
3. Phase A, with C running in parallel as the standalone piece.
4. B once A’s statement is fixed; D1 any time after the foundation.
5. A6, D2 and E4 as research extensions.
