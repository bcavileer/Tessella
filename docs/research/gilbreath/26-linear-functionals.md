# Note 26 — Linear functionals of a row

**Status:** the linear route is closed, in Lean for residue-determined weights and by
measurement for self-determining window functionals. The second half is a cheap negative:
every candidate dies to counting, not to anything about the primes. What stays open is the
non-linear case, and this note says exactly where the line now falls.

## Why this was opened

`cellwise_avatar_eq_parity` (in
[`GilbreathCriterion.lean`](../../../proofs/Tessella/Proofs/Core/GilbreathCriterion.lean))
proves that the parity character is the only *cellwise* avatar of the difference step: a map
`f` on single entries with `f(|x − y|) = f(x)/f(y)` must be `f(n) = f(1)^n` with `f(1)` of
order at most 2. Its section docstring went on to say that this is "why the only linear
avatar of the triangle is mod 2". **That does not follow, and the claim has been removed.**
A functional of a whole row is not a cellwise map, and the theorem is silent about one.

The prompt to check came from outside. `atlas-lean`'s Ducci modules
(`library/MathlibExt/NumberTheory/Ducci*.lean`, after Lewis and Tefft, *INTEGERS* **26**
(2026), A17) prove

```
ducci_pred_iff : (∃ y, ∀ i, y i + y (i + 1) = x i) ↔ ∑ i, (−1)^i * x i = 0
```

for the linear cyclic map `x_i + x_{i+1}` over `ZMod m` on an even cycle. The criterion is
an alternating sum over the whole row — a global functional, deciding invertibility. It is
not a cellwise map and it carries real information, which is what made the over-read worth
correcting rather than merely noting. Over `ℤ` with absolute values the alternating sum is
not preserved: their proof telescopes to `y 0 − y n`, and `|x − y|` destroys the
telescoping. So this is not a ready-made invariant for us. It is a *class of candidate the
cellwise theorem does not exclude*.

## What is proved

[`GilbreathLinearAvatar.lean`](../../../proofs/Tessella/Proofs/Core/GilbreathLinearAvatar.lean),
`sorry`-free, standard axioms only, in the research audit.

A weight `c : ZMod m` is *residue-determined* when its contribution to a difference step
depends only on the residues of the two inputs:

```
∀ a b a' b', (a : ZMod m) = a' → (b : ZMod m) = b' → c * |a − b| = c * |a' − b'|
```

* `linear_avatar_two_torsion` — such a `c` satisfies `2 * c = 0`, for `1 < m`.
* `two_torsion_factors_parity` — a 2-torsion `c` satisfies `c * a = c * b` whenever
  `a ≡ b (mod 2)`.
* `two_torsion_odd_eq_zero` — for odd `m`, a 2-torsion `c` is zero.
* `linear_avatar_eq_parity` — the two consequences together.

The obstruction is the sign, and one pair of instances exposes it: residues cannot tell
`|0 − 1| = 1` from `|m − 1| = m − 1`, because `0 ≡ m`, yet the two values are `1` and `−1`.
So `c = −c`.

The conclusion is sharper than the cellwise one in one direction: for an odd modulus the
class is *empty*, not merely coarse. The hypothesis quantifies over all pairs `a, b`, which
makes the theorem unconditional but blind to a fact about the real triangle — the entries
are bounded by the largest halved gap, so for a modulus above that bound the witness pair
never occurs. That gap is what the probe is for.

## What was measured

`workloads/gilbreath/phase-b/functional.c`. A window functional of width `K` with weights
`c` over `Z/M` sends a row `x` and an offset `j` to `F_j(x) = ∑_i c_i x_{j+i} (mod M)`, and
is **self-determining** when `F_j(|Δ|x)` is a function of `F_j(x)`: whenever two tested
windows agree on `F` of a row, they agree on `F` of the row below. A nonzero
self-determining functional would be a reduction of the row, coarser than the row itself,
closed under the step — which is the property that makes parity useful, asked of a linear
form.

Note that parity is *not* in this class and is not expected to pass: parity's relation is a
homomorphism over the pair `(x, y)`, not a determinism property of one functional's value.
The class is a different one, and nothing is known to be in it.

**Sweep.** `K = 1..6`, `M = 2..16`, all 50,871,882 weight vectors, over 200 rows of the
triangle above the primes below 10⁶ (78,497 halved gaps); repeated to 2,000 rows above 10⁷
for `K ∈ {3, 6}`, `M ∈ {2, 16}`.

**Result: no nonzero survivor anywhere.** The only survivor in any cell is the all-zero
weight, which survives vacuously and is reported separately.

**And the result is cheap.** The `LONGEST` diagnostic — the retired weight that lasted the
most windows — never exceeds 17:

| `K` | `M = 2` | `M = 8` | `M = 16` |
|---|---|---|---|
| 1 | 1 | 1 | 1 |
| 2 | 6 | 12 | 12 |
| 4 | 6 | 12 | 15 |
| 6 | 6 | 12 | 17 |

A sliding window produces thousands of constraints per row against `M` slots in the map
`g`, so pigeonhole retires every candidate almost at once. On a `--shuffle` control — the
same multiset of halved gaps, order discarded — the figures are 3 to 17, in several cells
*longer* than on the primes. **The negative is therefore structural, not arithmetic**: it
says a single linear functional's value carries too little information to determine its
successor, and it would say the same of any sequence with this spread of values.

**The slack version.** `--head` tests only the window at offset 0, one constraint per row
instead of one per column — the restriction the conjecture is actually about. Over 5,000
rows above 10⁷:

| `K` | primes | shuffled |
|---|---|---|
| 1 | 2 | 3–5 |
| 2 | 6 | 3–7 |
| 3 | 6 | 3–12 |
| 4 | 6 | 4–12 |

Still no survivor, still no separation from the control, and the control again lives longer
in most cells. One small regularity: on the primes the longest-lived weight is `(1,1,0,…)`
at exactly 6 rows, for every `K ≥ 2` and every modulus tested. Not pursued.

**The probe is not blind.** Its positive control is a constant row: every entry below one is
zero, so every weight is self-determining, and the probe reports all of them (8 of 8 at
`K = 2`, `M = 3`). The brute force `self_determining_functionals` in
[`tests/reference.py`](../../../workloads/gilbreath/tests/reference.py) shares no code with
the C and agrees with it on the primes, on crafted rows and in head mode;
[`tests/test_functional_reference.py`](../../../workloads/gilbreath/tests/test_functional_reference.py)
holds seven tests.

## Where the line now falls

Closed:

* cellwise avatars into an abelian group — `cellwise_avatar_eq_parity`;
* residue-determined linear weights — `linear_avatar_eq_parity`, and empty for odd modulus;
* self-determining linear window functionals, `K ≤ 6`, `M ≤ 16` — measured, and for a reason
  that has nothing to do with the primes.

Open, and not addressed by any of the above:

* **non-linear functionals of a row.** `cellwise_avatar_eq_parity` needs a cellwise map and
  `linear_avatar_eq_parity` needs a linear form; a global functional that is neither is
  excluded by neither. This is where the Ducci criterion sits, and it is the honest
  remainder of this thread.
* functionals whose successor is determined by *more* than their own value — a pair of
  functionals, or a functional together with boundary data. The probe's design cannot ask
  this, and the pigeonhole effect above suggests any version with a small codomain will die
  the same way. Mod 2 there is a clean instance: `(−1)^j ≡ 1`, so the alternating sum is the
  row sum, and the next row's sum is `x_0 + x_{w−1} (mod 2)` — determined by this row's two
  endpoints. That is elementary parity bookkeeping already inside the picture of
  [note 24](24-mod-four-census.md), not a new invariant, and it is recorded here only
  because it is the shape such a relation would take.

## What this does not touch

Gilbreath's conjecture. Nothing here is about the primes: the Lean half is a statement about
`ZMod m` and absolute differences, and the measured half reproduces itself on a shuffled
control. The value of the thread is in knowing that the linear route is exhausted, and in
the correction to a docstring that had been asserting more than its theorem.
