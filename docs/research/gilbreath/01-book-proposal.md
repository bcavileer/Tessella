# Proposal: a Tessella book on Gilbreath’s conjecture

Dec 19, 2026 · Exported from the [working doc](https://claude.ai/artifact/TWAb8XFccuBs846jABwkCv). See the [index](README.md) for status and caveats.

## Recommendation

Worth doing, as a short exploratory book rather than a new series. Gilbreath’s triangle fits Tessella’s model unusually well: everything is whole-number arithmetic, the figure data is a plain table Lean can emit, and the key facts from the video (parity, rows never grow, the self-protecting wall, rule 90 below the wall) are each small, honest Lean theorems. It also builds a bridge to the planned cellular-automata book in Differential Equations & Dynamics.

The roadmap’s main track is still *Numbers on the Line*, then *Periodic Tilings*. The roadmap explicitly welcomes detours, so I’d treat this as one: pilot the Lean module plus the first three chapters, and decide on the rest after seeing them. Nothing here is built yet; this is a sketch.

## Where it sits

- **Series:** Number Theory (existing, MSC `11`). The repo’s rule is that new subjects get their own book, not a new series, when a series already fits.
- **Book:** *Number Theory II · Gaps Between Gaps* (slug `gaps-between-gaps`), at `app/src/content/number-theory/gaps-between-gaps/`.
- **MSC2020:** primary `11A41` (primes); secondary `11N05` (distribution of primes) and `37B15` (cellular automata), the last one linking it to the planned Dynamics series.
- **Book blurb (draft):** “Write the primes in a row, take the differences, and repeat. Why every row seems to start with 1.” No Lean in the blurb, per the copy rules.

## Chapter outline

Each chapter follows the Author guide: one claim, 2–4 paragraphs, an instrument that carries the argument, and a proof boundary. Every chapter would still need its own pitch and approval before it is written.

### Part 1 · The triangle

1. **Differences of differences.** Claim: under the primes, every row of gaps checked so far starts with 1. The reader builds the triangle by hand for the first dozen primes (drag a new prime in, watch a diagonal of new entries appear), then scrubs out to a few hundred primes. Near miss: start from a row that isn’t the primes (say 2, 3, 7, 8) and watch the leading 1 fail.
2. **Why everything after the first entry is even.** Claim: below the first row, every entry except the leading one is even. The instrument colours odd and even entries; the reader sees that only 2 is even among primes, so only the left edge can be odd. *Lean theorem.*
3. **Rows never grow.** Claim: the largest entry of a row is never larger than the largest entry of the row above. The reader picks any pair and sees the difference of two numbers is at most the larger one. Sets up: a big gap can only fade, never grow. *Lean theorem.*
4. **A wall of ones and twos.** Claim: if a row starts with 1 and its next j entries are all 0 or 2, the next row starts with 1 and its next j − 1 entries are all 0 or 2. This is the “self-protecting wall”. The reader drags a disturbance toward the wall and watches it either get absorbed or (in a non-prime row) break through. *Lean theorem; this is the central chapter.*

### Part 2 · Meteors and the wall

5. **Meteors.** Claim: a big gap sends a streak down the triangle that fades before it reaches the left edge, as far as anyone has checked. The figure zooms to the largest gap among the first million primes (154, after 4,652,353) and follows it down. A quick check I ran (Python, not Lean) found every entry, except the leading 1, is 0, 1 or 2 by row 147 of the first million primes. In fact row 147 is 1 followed only by 0s and 2s all the way across, so the wall theorem settles every later row. That fits the tendency, not a rule, for a gap of size g to fade in roughly g rows. *Evaluation, not a theorem.*
6. **Below the wall, a pattern of triangles.** Claim: where entries are only 0 and 2, each one is 2 exactly when the two above it differ, which is rule 90, and that draws Sierpinski’s triangle. The figure switches from the prime triangle to the pure rule 90 pattern and back. *Lean theorem (a short lemma: for a, b in {0, 2}, |a − b| = 2·(a xor b)).* Cross-links to the future CA book. The same paper shows any value d can play the role of 2 here: a row taking only 0 and d keeps that form, and a single nonzero entry draws Sierpinski’s triangle. That is a good near miss for the instrument.
7. **What is known.** Not a claim chapter but a short closing one, or folded into field notes. Gilbreath’s conjecture is open (Gilbreath 1958, and Proth already in 1878) and has been checked for the first 3.34 × 10^11 rows (Odlyzko 1993). Chase proved that it holds almost surely when the gaps are replaced by uniform random numbers whose range grows slowly (Math. Annalen, 2024). Chase, Hunter and Tao proved that it holds almost surely, after finitely many rows, in the Cramér random model, where normalized gaps are independent geometric random variables of average size about (log n)/2. They also gave a deterministic criterion: assuming a Cramér-type bound on gaps, the only ways it can fail are a long block of zeros or a very long block taking only the two values 0 and d (d ≥ 2) ([arXiv 2607.08712](https://arxiv.org/abs/2607.08712), July 2026). Neither result proves the conjecture for the actual primes. *Prose only; sourced.*

## How the Lean-generated figure fits

This follows the existing *Numbers on the Line* pattern exactly (`proofs/Tessella/Exact/NumberLine.lean` → `proofs/Tools/EmitNumberLine.lean` → `npm run build:figures` → typed loaders in each instrument’s `data.ts`).

- **Exact definitions:** `proofs/Tessella/Exact/Gilbreath.lean`, Mathlib-free and Float-free as the CI gate requires: a sieve of Eratosthenes over `Nat`, `gapRow : List Nat → List Nat` (absolute differences), and `triangle n k` (the first k rows over the first n primes).
- **Emitter:** `proofs/Tools/EmitGilbreath.lean`, a new `emit_gilbreath` exe in `lakefile.toml`, writing fingerprinted JSON under `@generated/figure-data/`:
  - `gilbreath-triangle.json`: the full triangle over the first 200 primes (about 20,000 numbers), for chapters 1–4.
  - `gilbreath-meteor.json`: a window around the gap of 154, about 160 rows by 320 columns. Entry (row k, column j) depends only on primes j to j + k, so this window needs only a few hundred primes near 4.65 million.
  - `gilbreath-depth.json`: per row up to about 160, the largest entry and the first column where an entry exceeds 2, over the first million primes. This needs the full sieve to about 15.5 million, which a compiled Lean exe does in seconds.
- **Instrument:** one chapter-local triangle renderer (rows offset by half a cell, colours by value: blank for 0, ink for 1, light for 2, accent for 3 and up), with scrub, zoom and a `role="status"` readout. TypeScript only draws and selects rows; it never computes a difference. The renderer stays beside the book until a second book needs it, then moves to the instrument kit.
- **Theorems:** `proofs/Tessella/Proofs/Core/Gilbreath.lean` (Mathlib allowed here), stated about the Exact definitions: `gap_even` (parity), `gap_max_le` (non-growth), `wall_persists` (the wall lemma), `gap_xor` (rule 90). All four are short, and their statements are the chapter claims, so they pass the “a theorem only when it is the chapter’s claim” rule.
- **Proof boundary wording:** “Gilbreath holds for the first million primes” would be an evaluation emitted from Lean definitions, not a theorem. I’d avoid `native_decide` for it, since the headline ledger audits for standard axioms only.

## Before writing

- **Corrections to the video.** Cite Chase, Hunter and Tao, *Gilbreath’s conjecture: a Cramér random model and a deterministic analysis* ([arXiv 2607.08712](https://arxiv.org/abs/2607.08712)), as a preprint. Odlyzko 1993 (Math. Comp. 61, 373–380) is the source for the 3.34 × 10^11 computation. These points from the video should not be repeated:
  - “The gap after the kth prime would need to be bigger than 2^k to break it” is wrong. A gap of about k is enough: about 136 after the first 100 primes, about 1,564 after 1,500, because a big gap loses about 1 per row. The paper’s 2^(k+1) remark is about gaps that are *enough* to break the pattern, not the minimum.
  - The number of primes below 10^13 is 346,065,536,839 (the video’s digits are slightly off).
  - “Equal to or less than the size of the gap” for how far a meteor travels is a tendency, not a rule.
  - “Independent of all the other subtleties of the primes” overstates the paper, which proves results for random models and a conditional deterministic criterion.
- **Reader prerequisites:** what a prime is and what an absolute difference is. Both can be established on the page in chapter 1; neither needs its own chapter.
- **Wikipedia cache:** add Gilbreath’s conjecture and Rule 90 to `references/` via `npm run fetch:references` for fact-checking (never copied into content).

## Effort and risk

- **Lean:** small. Exact defs and emitter are about the size of `NumberLine.lean`; the four theorems are list-induction lemmas.
- **Instrument:** medium. One renderer shared by all chapters, with a zoom mode for the meteor.
- **Main risks:** the conjecture is open, so every proof boundary has to separate theorems from evaluations precisely; and the meteor data size, which the window design above keeps small.
- **Suggested pilot:** Lean module + emitter + chapters 1, 2 and 4. If that reads well, add 3, 5 and 6.
