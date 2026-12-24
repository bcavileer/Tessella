# Folds, separation and towers in Lean

Written 20 December 2026. Three modules, all under `proofs/Tessella/Proofs/Core/`:

| Module | Contents |
|--------|----------|
| `GilbreathFolds.lean` | Fold facts, the window, the explicit hole, both corner folds in general position, separation |
| `GilbreathTowers.lean` | Triangles and inheritance, parentage, towers, existence of an attained tower, large shadow, pinned top entries |
| `GilbreathTowerCount.lean` | The tower count, by height and in total |

All three are in the research axiom audit (`researchModules` in
`proofs/Tools/CheckHeadlineAxioms.lean`): 734 theorems in 11 research modules, standard axioms
only, with no `sorry` and no `native_decide`. They are stated on the same infinite-sequence
array `val a i j` as the wall, window and cellular-automaton modules, so they compose with them
directly.

## What is proved

Notation: the array over a : ℕ → ℕ has `val a 0 j = a j` and
`val a (i+1) j = |val a i j − val a i (j+1)|`. A *fold* of v through creases w₀, …, w_{r−1}
is v ↦ |v − w₀| ↦ |· − w₁| ↦ …, written `fold w v`.

**Folds** (Perez Ibarra–Flores Rodriguez, arXiv 2612.17568, Lemma 2.2):

- `fold_succ`: a fold sends v and v + 1 to two consecutive integers.
- `fold_parity`: fold w v ≡ v + Σw (mod 2).
- `fold_ge` and `fold_of_le`: fold w v ≥ v − Σw, with equality once v ≥ Σw (beyond the
  creases a fold is a translation).

**The window** (their Proposition 2.3): `fold_sum` (Σw folds to 0), `fold_sum_succ` (Σw + 1
folds to 1), `le_of_fold_le_one` (every v folding into {0, 1} is at most Σw + 1).

**The explicit hole** (`hole_of_not_test`, `exists_deepest_failure`, `exists_hole`). If the
completeness test w_r ≤ 1 + Σ_{i>r} w_i fails, take the deepest failing index r. Then the prefix
sum v = w₀ + … + w_{r−1} folds to at least 2. So an incomplete antidiagonal has a concrete hole
v ≤ Σw. This is a separate lemma from the equivalence `complete_iff` already in
`GilbreathWindow.lean`.

**Corner folds** (their Lemma 2.1, in general position). For every location (I, j):

- `corner_right`: `val a I j` is the right corner a(j + I) folded down the antidiagonal
  `val a r (j + I − 1 − r)`, r < I.
- `corner_left`: `val a I j` is the left corner a(j) folded down the diagonal `val a r (j + 1)`,
  r < I.
- `rightDiag_congr` and `leftDiag_congr`: the right creases depend only on a(j), …, a(j+I−1), and
  the left creases only on a(j+1), …, a(j+I).

`fold_antidiag` in `GilbreathWindow.lean` is the case j = 0 of `corner_right`.

**Separation** (Chase–Hunter–Tao, arXiv 2607.08712, Lemma 3.11; PF Lemma 2.5).
`separation_left` and `separation_right`: for d ≥ 2, changing only a(j) (or only a(j + I)), no
two consecutive values put (I, j) in {0, d}. The proof is one line from the corner folds and
`fold_succ`. It covers the sets {0, d}, the only ones CHT apply it to. The general 2-separated set
D of CHT's statement is not stated here.

**Triangles and parentage** (CHT Lemmas 3.7 and 3.8). `triangle_closed`: any property of
values closed under |x − y| passes from a top block to its whole triangle; `triangle_le` and
`triangle_zero_or` are the cases ≤ d and {0, d}. `parentage` is CHT's three-way Lemma 3.8, and
`parentage_up` is the two-way form the towers use.

**Towers** (CHT Definition 3.12, Lemmas 3.13 and 3.14).

- `Tower i₀ j₀ L₀ D`: triangles s = 0, …, k − 1 with top blocks (depth s, left s) + [len s] and
  values 2 ≤ d 0 < … < d (k−1) ≤ D, chained as in CHT's axioms (i)–(iii); `Tower.Attained a T`
  says every top block is {0, d s}-valued and attains d s.
- `Tower.sum_len`: the side lengths add up to L₀. `Tower.height_le`: k + d 0 ≤ D + 1.
- `exists_attained_tower`: a triangle with entries at most D and bottom vertex at least 2 has an
  attained tower whose first value is the bottom value.
- `Tower.shadow`: every entry of the big top block shares its left position or its right position
  with an entry of the top block of some triangle in the tower.

**Every top entry is pinned** (PF Proposition 2.6 without the count).

- `Tower.pins`: in an attained tower over the first n entries, every index m < n shares a left or
  right position with an entry (I, j) valued in {0, d} for some d of the tower, and the values of
  a(m) that keep (I, j) in {0, d}, all other entries fixed, contain no two consecutive integers.
- `pinned_of_large_bottom`: the same with no tower in the statement. If a(t) ≤ D for t < n and
  `val a (n − 1) 0 ≥ 2`, every m < n is pinned by some d with 2 ≤ d ≤ D.

This is the deterministic input of CHT Theorem 1.2: a failure of Gilbreath's property at depth
n − 1 forces every one of the n entries into a 2-separated set fixed by the entries on one side.

**The count** (CHT Lemma 4.4, PF inequality (2)).

- `card_towers_height_le`: at most C(D − 1, k) · C(n − 1, k − 1) · C(n + k − 1, k − 1) towers of
  height k, via the injective encoding `Tower.encode` into three sets of fixed size.
- `card_towers_le`: the towers over the first n entries are finitely many, at most
  2^D · C(n + D, D)².

## Provenance

The tower part ports the proofs of Leonardo Arzeno's
[gilbreath-lean4](https://github.com/LeonardoArzeno/gilbreath-lean4) (Apache-2.0) at commit
`ea8d7fc686fe9b05ca010d889e6d2b2839fe427a` (8 December 2026), Lean v4.32. Arzeno works on their own
array `E e i j` with `dif`, which is the same recurrence as `val a i j` with `absDiff`. The ported
proofs keep Arzeno's structure, restated on `val` under Lean v4.37 and our Mathlib, with English names
and `replaceAt` in place of `Function.update`. Both module headers credit the source file and
commit.

| Here | Source | Arzeno (file, theorem) |
|------|--------|------------------------|
| `InTriangle`, `inTriangle_top`, `inTriangle_bottom` | CHT §3.1 | BaseCombinatoria: `NoTriangulo`, `noTriangulo_topo`, `noTriangulo_fundo` |
| `triangle_le` | CHT Lemma 3.7(ii) | BaseCombinatoria: `heranca_le` |
| `triangle_zero_or` | CHT Lemma 3.7(iii) | BaseCombinatoria: `heranca_zero_d` (Arzeno's proof goes through `E_zero_ou_d`; ours through the shared `triangle_closed`) |
| `mod_eq_of_absDiff`, `parentage` | CHT Lemma 3.8 | BaseCombinatoria: `mod_eq_of_dif_zero_or_d`, `parentesco` |
| `parentage_up` | corollary of Lemma 3.8 | BaseCombinatoria: `parentesco_sobe` |
| `separation_left`, `separation_right` | CHT Lemma 3.11, PF Lemma 2.5 | BaseCombinatoria: `separacao_esq`, `separacao_dir` (same statement for any 2-separated D; Arzeno's proofs use `borda_esquerda` and `borda_direita`, ours the corner folds; not ported) |
| `Tower`, `Tower.Attained`, `Tower.attained_triangle` | CHT Definition 3.12 | BaseCombinatoria: `Torre`, `torre_atingida`, `torre_triangulo_zero_d` |
| `Tower.sum_len`, `Tower.height_le` | CHT §3.3 | BaseCombinatoria: `torre_soma_comprimentos`, `torre_altura_le` |
| `climb`, `existsTower_aux`, `exists_attained_tower` | CHT Lemma 3.13 | BaseCombinatoria: `sobe_bloco_zero_d`, `existe_torre_aux`, `existe_torre_atingida` |
| `Tower.shadow` | CHT Lemma 3.14 | BaseCombinatoria: `torre_sombra_grande` |
| `Tower.ext_of_k`, `Tower.depth_strictAnti`, `Tower.left_monotone`, `Tower.len_det`, `eq_of_strictMono_image_eq` | Lemma 4.4 setup | ContagemTorres: `torre_ext_same_k`, `torre_topI_anti`, `torre_topJ_mono`, `torre_topL_det`, `eq_of_strictMono_image_eq` |
| `Tower.encode`, `Tower.encode_injective` | Lemma 4.4 | ContagemTorres: `codificaTorre`, `codificaTorre_injective` |
| `card_towers_height_le` | Lemma 4.4 by height | ContagemTorres: `lema_4_4_altura` |
| `Tower.k_le`, `card_towers_le` | Lemma 4.4, PF (2) | ContagemTorres: `torre_k_le_D`, `contagem_torres_nat` |

Not ported: the probability layer (`lema_4_3_geral`, `proposicao_4_1_geral`, `teorema_1_3_geral`)
and the rest of the repository. Arzeno's real-valued bound `contagem_torres_real` is now done
(24 Dec): `card_towers_le_real` gives
`Nat.card (Tower 0 0 n D) ≤ 2^D · (e·n/D + e)^(2D)`, the form CHT's Proposition 4.1 uses, from
the ported `card_towers_le` via `choose_le_exp_pow` (`C(n + D, D) ≤ (e(n + D)/D)^D`, from
Mathlib's `Nat.choose_le_pow_div` and `Real.pow_div_factorial_le_exp`). The binomial form stays
the sharper of the two; the relaxation is for feeding into estimates.

> **Stale (corrected 24 Dec).** This note and note 20 said CHT Theorem 1.2 (probability) was out
> of scope. It is not: with the deterministic side closed, the probability layer is the main
> track. See the README's Phase A item.

**New here** (not in Arzeno's repository; [note 06](06-who-else-is-working.md) found no other
Lean formalization of these):

- the explicit hole, `hole_of_not_test` with `exists_deepest_failure` and `exists_hole`: the
  point outside the window in PF Proposition 2.3, as a statement separate from Muney's criterion;
- both general-position corner folds, `corner_right` and `corner_left`, with their locality
  lemmas `rightDiag_congr` and `leftDiag_congr`;
- the fold facts as stated (`fold_succ`, `fold_parity`, `fold_ge`, `fold_of_le`) and the proof
  of separation from the corner folds;
- `Tower.pins` and `pinned_of_large_bottom`, which combine Lemmas 3.13 and 3.14 with separation
  into the single statement PF use.

## Notes on the sources

- CHT's proof of Lemma 3.13 begins "Set p₁ ≔ I_*^{−∞}". From the rest of the proof it must be
  the bottom vertex I_*^{+∞}: d₁ is the value there, which the hypothesis makes at least 2.
- CHT's Lemma 3.14 gives a point p′ in some triangle of the tower. Arzeno's version, kept here,
  gives a point of that triangle's top block, which is stronger and is what `Tower.pins` needs.
- PF's top row is ours minus 1 (see [note 18](18-antidiagonal-completeness.md)); the lower rows,
  and hence every statement above about rows 1 and below, agree.
