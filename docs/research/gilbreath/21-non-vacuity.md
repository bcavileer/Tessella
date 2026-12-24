# Can the hypotheses be met?

Written 20 December 2026. A theorem whose hypotheses can never hold together proves nothing,
and the kernel will not notice. This note goes through the Gilbreath research theorems in
`proofs/` whose hypotheses are not obviously satisfiable, and records how each one is known to
be non-vacuous. It complements the axiom audit, which checks how a theorem is proved, not
whether its statement says anything.

## The deterministic criterion

`uniform_hypotheses_satisfiable` (in `GilbreathCriterion.lean`) gives an explicit sequence,
`witness`, that meets every hypothesis of `deterministic_criterion_uniform` with M = 1,
L = K = 12, N = 880 and N' = 0:

- the parameter condition 2·25 + (576 + 12 + 240) = 878 < 880;
- (i) every entry is 0 or 1, so at most 2;
- (ii) no row of the triangle over the 880 entries holds 12 zeros in a row;
- (iii) no {0, 2}-valued block of length at least 12, at any depth up to 828.

The sequence was found by a local search ([`search.c`](../../../workloads/gilbreath/witness/search.c): flip one entry when that does not add a zero run;
880 entries from a random start; `search 12 1` prints this one). Its 880 bits are stored as one hexadecimal number. On 0/1
rows the map is exclusive or, so the check runs on bit operations: the next row is
`(r ^^^ (r >>> 1)) % 2^(n − 1)`, and a row has no L zeros in a row exactly when the low
n + 1 − L bits of `r ||| (r >>> 1) ||| … ||| (r >>> (L − 1))` are all set. `bitsOk_sound`
proves that the bit check implies (ii) for any 0/1 sequence. The check itself is
`witness_bitsOk`, evaluated by `decide +kernel` in about a second. A list-based version of
the same check took about two minutes in the kernel.

What the witness shows and does not show:

- The hypotheses of the uniform form, and so of `deterministic_criterion_gen`, are consistent.
  In particular (ii) can hold on every row of a triangle on 880 entries with L = 12, which is
  the hypothesis the measurements of note 15 say is hardest to control.
- The conclusion is trivial for this witness: a 0/1 sequence keeps every entry at most 1.
- A second witness, `witness2`, has entries in {0, 1, 2}: 288 of its 880 entries are 2, and a 2
  survives to row 10 (`witness2_two_at_row_ten`, by `decide +kernel`).
  `uniform_hypotheses_satisfiable_two` proves it meets the same hypotheses, so here the
  conclusion is not automatic. The proof uses `val_mod_two` (the array mod 2 is the array of
  the entries mod 2): the parity bits pass the same bit check, so every window of 12 in every
  row holds an odd entry. That gives (ii) and (iii) at once, since a {0, 2} block has no odd
  entry. Its bottom entry is even (`witness2_bottom_even`, computed on the parity bits by
  `decide +kernel`), so it is 0 or 2. With M = 1 every entry is at most 2, so an odd bottom
  entry would be 1 and the conclusion would follow from parity alone; an earlier choice of
  witness had that defect. For this one parity allows 2, and only the theorem rules it out.
  Done 24 Dec: `witness2_bottom_zero` draws that conclusion in Lean, applying the uniform form
  to `uniform_hypotheses_satisfiable_two` and cutting the result against `witness2_bottom_even`
  to get bottom entry 0. Until then the step was asserted in a docstring only, though
  `witness3_bottom` had long done the same for M = 2.
- With M = 1 and K = 12, hypothesis (iii) forces an odd entry in every window of 12 down to
  row 828, and that kills 2s quickly. A local search over top rows in {0, 1, 2}
  ([`search3.c`](../../../workloads/gilbreath/witness/search3.c), four seeds, 60,000 flips each)
  never kept a 2 past row 10. A witness where a large entry travels deep needs M ≥ 2.
- **A witness with M = 2** (`GilbreathWitness.lean`, 20 Dec). `witness3` has 20,597 entries
  in {0, …, 4}: 10,195 zeros, 10,175 ones, 71 twos, 109 threes and 47 fours.
  `uniform_hypotheses_satisfiable_four` proves it meets every hypothesis of the uniform form
  with M = 2, L = K = 24 and N' = 0. N = 20,597 is the smallest length allowed:
  856L + 2K + 4 = 20,596.
  - An entry at least 2 survives to row 31 (`witness3_two_at_row_31`: a 2 at column 237), against
    row 10 for M = 1. The bottom entry is even (`witness3_bottom_even`), so parity leaves 0, 2
    and 4 open. Applying the theorem settles it: `witness3_bottom` proves the bottom entry is 0,
    a case parity alone cannot decide.
  - The proof splits the triangle in three. Every window of 24 in every row holds an odd entry:
    the parity bits pass `bitsOk`, all 20,597 rows in about 20 seconds of kernel time. That
    gives (ii), and (iii) for d = 2 and 4. For d = 3 an odd entry might be 3, so two more facts
    are needed. Entries above 1 occur only in the first 400 columns of row 0
    (`w3_planes_small`), so everything to the right of column 400 is 0 or 1
    (`witness3_right_le`). And rows 0 to 32 over the first 456 entries are computed as lists
    (`topOk`): each window of 24 in rows 0 to 31 holds an entry other than 0 and 3, and row 32
    has no entry above 1, so no deeper row does either (`witness3_deep_le`).
  - Found by [`search4.c`](../../../workloads/gilbreath/witness/search4.c) in about a minute. Its
    parity phase needed 4 flips to clear the 27 zero windows of a random start. It was checked
    first by brute force on the full triangle
    ([`verify4.c`](../../../workloads/gilbreath/witness/verify4.c)): longest zero run 23 and longest
    {0, d} run 23.
  - A first version computed rows of all 20,597 entries as lists in the kernel. It ran out of
    memory and took the container down, which is why only the 456-entry prefix is computed as a
    list.
- For L = 10 the same search left 4 positions ending a zero run of length L within a 200-second run, and for L = 8 it
  left 190, so the smallest L for M = 1 is near 11–12.
- The paper's geometric form (`deterministic_criterion`, and the `_seq` and `_list`
  corollaries) needs R₀ ≥ 6·L·8^M, R₁ ≥ 4R₀ and N > 2R_M: N > 4,608 for M = 1 and L = 12. No
  witness was built for it, but random 0/1 sequences make (ii) hold with L near
  log₂(N²/2), so one of length about 5,000 with L ≈ 15 is expected to exist. Not checked.

## The other theorems

| Theorem | Hypotheses | Why they can hold |
|---|---|---|
| `pinned_of_large_bottom` (note 19) | entries at most D on the first n columns, bottom entry at least 2 | the one-entry sequence 2 with n = 1, D = 2 |
| `wallCertificate_sound` (pilot) | the wall certificate passes at some depth | it passes for the first million primes at depth 147, checked by evaluation in `Tests/Gilbreath.lean` (not by the kernel) |
| `gilbreath_iff_halfGap_heads` (note 20) | none: an equivalence | – |
| `hasPreimage_iff_ends`, `imageCount_two`, `imageCount_three` (note 14) | none beyond D | – |
| `step_sensitiveOn_wallSet`, `step_not_isEquicontinuityPointOn_wallSet` (note 14) | x in the wall set | the wall set is not empty: the all-zero row and 1, 0, 0, … are in it |
| `isBlockingOn_wallSet` (note 14) | the word "1" at column 0, inside the wall set | 1, 0, 0, … |
| `exists_semiconj_reduceMod_iff` (note 14) | m ≠ 0 | – |
| Tower existence and count (note 19) | bounded entries and a bottom entry at least 2 | as for `pinned_of_large_bottom` |

## Definitions against the literature

Non-vacuity is half of the question raised by audits of large formal proofs. The other half is
whether the definitions say what the paper says. Here that rests on the mapping tables in
notes 19 and 20 (our names, the paper's lemma numbers, Arzeno's and guido-91's names) and on
`GilbreathCHT.lean`, which proves that guido-91's list definitions agree with `val`. The match
between `val` and the paper's array is checked by reading, not by machine.
