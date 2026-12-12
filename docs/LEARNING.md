# Learning resources and mathematical background

Background notes on the mathematics, physics, history and art behind Tessella's
tilings. This is a living guide and reference — both for curious readers and as
source material for future in-app explanations.

## How the pieces fit together

| Layer | Mathematical object | Role in Tessella |
| --- | --- | --- |
| Algebra | Cyclotomic ring `ℤ[ζ₁₀]` | Exact, drift-free integer arithmetic using `Φ₁₀(X) = X⁴ - X³ + X² - X + 1 = 0` |
| Geometry | Penrose tiles (P1, P2 kites & darts, P3 rhombi) | Local 5-fold and 10-fold rotational symmetry without translational repetition |
| Physics | Quasicrystals and cut-and-project model sets | Real-world atomic structures with long-range order that never repeat |

## 1. Geometry: the crystallographic restriction and 5-fold symmetry

In the 2D Euclidean plane, any pattern that repeats periodically on a grid
(translational symmetry) can only have **2-, 3-, 4-, or 6-fold** rotational
symmetry. This is the *crystallographic restriction theorem*.

- **The pentagon problem:** Regular pentagons have `108°` interior angles, which
  do not divide `360°`. Try laying them edge-to-edge on a flat floor and they
  inevitably leave awkward gaps.
- **Breaking periodicity:** In the 1970s, Roger Penrose showed that giving up
  translational repetition unlocks 5-fold (and local 10-fold) rotational
  symmetry across the entire plane using a small set of tiles and matching
  rules: first **P1** (pentagons, boats, stars and diamonds), then **P2** (kites
  and darts) and **P3** (thin and thick rhombi).
- **Higher-dimensional projection:** A 2D Penrose tiling can also be understood
  via the *cut-and-project* construction: slicing a completely regular, periodic
  5-dimensional hypercubic lattice `ℤ⁵` at an irrational angle. The five basis
  vectors of 5D space project onto the 2D plane as the 5th roots of unity
  (`1, ζ², ζ⁴, ζ⁶, ζ⁸`), explaining why the pattern has deep global order yet
  never repeats.

## 2. Algebra: cyclotomic fields and exact coordinates

The word *cyclotomic* comes from Greek roots meaning "circle-dividing." A
cyclotomic field `ℚ(ζₙ)` is built by starting with the rational numbers `ℚ` and
adjoining a primitive `n`-th root of unity `ζₙ = e^(2πi/n)`, which divides the
unit circle into `n` equal angles.

**Why this matters in Tessella:** Floating-point trigonometry (`cos(36°)`,
`sin(36°)`) accumulates rounding drift across deep subdivisions, making seam
matching and exact geometric proofs fragile. Instead, Tessella's exact Lean
Penrose P2 generator ([`Zeta10.lean`](../proofs/TessellaExact/Zeta10.lean))
works in the cyclotomic ring `ℤ[ζ₁₀]`, representing every vertex as four
integers:

```text
c0 + c1·ζ + c2·ζ² + c3·ζ³   modulo   ζ⁴ - ζ³ + ζ² - ζ + 1 = 0
```

Higher powers of `ζ` reduce back to four integer coefficients, turning rotation,
scaling and subdivision into exact integer arithmetic. (For hexagonal-family
tilings such as `3.4.6.4`, [`Q3.lean`](../proofs/TessellaExact/Q3.lean) plays
the analogous role with exact `(a + b√3)/2` coordinates.)

## 3. Physics: quasicrystals

For decades, physicists and crystallographers assumed 5-fold symmetry could not
exist in real solids because crystals were defined by periodic atomic lattices.

- **The 1982 discovery:** Materials scientist Dan Shechtman observed an
  aluminum–manganese alloy producing a sharp electron diffraction pattern with
  10-fold rotational symmetry — mathematically forbidden for any periodic
  crystal.
- **Mathematics as a lens:** Penrose tilings and cyclotomic cut-and-project
  *model sets* (Meyer sets) turned out to be the mathematical blueprint for
  **quasicrystals**: ordered solids whose atomic arrangement never repeats.
  Shechtman was awarded the 2011 Nobel Prize in Chemistry. As mathematicians
  often note, hints of non-repeating crystal structures had appeared decades
  earlier, but were overlooked until pure mathematics supplied the language to
  recognize them.

## 4. History, art and attribution

Ideas in tiling sit at the intersection of craft, art and formal mathematics, so
it is worth being clear about who discovered what and in what sense:

- **Girih tiles and Islamic geometric art:** Centuries before modern aperiodic
  tiling theory, medieval Islamic artisans built intricate decagonal strapwork
  using a five-shape toolkit known as
  [girih tiles](https://en.wikipedia.org/wiki/Girih_tile). Modern research has
  shown that some historical facades exhibit quasi-crystalline patterns closely
  related to Penrose tilings, constructed through geometric craft and
  subdivision traditions rather than formal proof of aperiodicity.
- **M. C. Escher:** [M. C. Escher](https://en.wikipedia.org/wiki/M._C._Escher)
  popularized regular divisions of the plane and wallpaper symmetry groups
  through woodcuts and lithographs, bridging mathematical symmetry and visual
  exploration.
- **Modern mathematical theory:** Roger Penrose formalized small aperiodic tile
  sets with local matching rules in the 1970s (building on earlier work on
  aperiodic Wang tiles by Hao Wang, Robert Berger and Raphael Robinson), and
  mathematicians including Nicolaas Govert de Bruijn and Robert Ammann developed
  the algebraic, multigrid and cut-and-project theory behind them.

## Further reading and videos

### Videos

- [5 and Penrose Tiling — Numberphile](https://www.youtube.com/watch?v=QTrM-UVcgBY)
  (Prof. John Hunton): Why regular pentagons leave gaps, Penrose's original P1
  breakthrough, the higher-dimensional slicing intuition, and Dan Shechtman's
  quasicrystal discovery.
- [The Infinite Pattern That Never Repeats — Veritasium](https://www.youtube.com/watch?v=48sCx-wBs34):
  Kites and darts, the golden ratio `φ`, Fibonacci spacing and quasicrystals.
- [Penrose tilings, quasicrystals and Islamic girih strapwork](https://www.youtube.com/watch?v=5y3ESeAv7kQ):
  Connects Penrose subdivision rules, quasicrystals and medieval girih patterns.
- [Crystallographic restriction and quasicrystals](https://www.youtube.com/watch?v=th3YMEamzmw&t=950):
  Why periodic lattices forbid 5-fold symmetry and how quasicrystals break the
  rule.
- [Roots of unity and cyclotomic fields](https://www.youtube.com/watch?v=JODhURzJH5g&t=13):
  Dividing the unit circle with primitive `n`-th roots of unity.

### Articles and references

- [Penrose tiling (Wikipedia)](https://en.wikipedia.org/wiki/Penrose_tiling)
- [Girih tiles (Wikipedia)](https://en.wikipedia.org/wiki/Girih_tile)
- [M. C. Escher (Wikipedia)](https://en.wikipedia.org/wiki/M._C._Escher)
- [Cut-and-project construction from `ℤ⁵` (arXiv:1809.09188)](https://arxiv.org/html/1809.09188v1)
- [What are Penrose tilings and how do they relate to quasicrystals? (MathOverflow)](https://mathoverflow.net/questions/107116/what-are-penrose-tilings-and-how-do-they-relate-to-quasicrystals)
- [Simons Center for Geometry and Physics — Quasicrystals archive](https://scgp.stonybrook.edu/archives/17092)
