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
- **Why only 2, 3, 4 and 6:** a rotation by `θ` that maps a lattice to
  itself has an integer matrix in a lattice basis, so its trace `2 cos θ` must
  be an integer. That only happens for `θ ∈ {0°, 60°, 90°, 120°, 180°}`.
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
- **A new definition of crystal:** in 1992 the International Union of
  Crystallography dropped periodicity from the definition. A crystal is now
  a solid with an essentially discrete diffraction pattern, so order is
  measured in frequency space rather than by a repeating unit cell.
- **Higher dimensions in real matter:** a 3D icosahedral quasicrystal is most
  simply described as a slice of a periodic 6D lattice; its *phason* defects
  behave like ripples through the extra internal dimensions. Some alloys,
  such as Ho–Mg–Zn, grow millimeter-scale grains with dodecahedral facets.
- **Plants and the golden angle:** five-fold symmetry is common in flowers.
  Sunflowers and pinecones place each new seed about `137.5° = 360°/φ²` from
  the last. Because `φ` is badly approximated by fractions, seeds never line
  up into spokes, and their spirals come in consecutive Fibonacci counts.
  Phyllotaxis is a radial packing, not a tiling, but it relies on the same
  property of `φ`.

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
- **Johannes Kepler:** in *De Nive Sexangula* (1611) Kepler asked why
  snowflakes have six corners and never five. In *Harmonices Mundi* (1619) he
  drew a pentagon–decagon–star patch (the "Aa" tiling) that resists repeating.
  He also called the golden ratio one of geometry's two great treasures.
- **Shrinking aperiodic Wang tile sets:** Robert Berger's 1966 proof that the
  domino problem is undecidable used 20,426 Wang tiles. Donald Knuth reduced
  a version of Berger's construction to 92 for *The Art of Computer
  Programming*. Raphael Robinson's 1971 redesign used 56 tiles. Jarkko Kari's
  arithmetic construction used 14, and Karel Culik reduced it to 13. In 2015
  Emmanuel Jeandel and Michaël Rao found an 11-tile set with 4 colors and
  proved that no smaller aperiodic Wang tile set exists.
- **Aperiodic monotiles:** until 2023, every known aperiodic set needed at
  least two shapes. The **Hat** (a 13-sided polykite) and the **Spectre**
  (which needs no reflected copies) showed that one tile can force
  aperiodicity.

## 5. Classifying plane tilings

For `k` regular polygons with `n₁, …, nₖ` sides to meet edge-to-edge at a
vertex, their interior angles `π(1 − 2/n)` must sum to `2π`:

```text
1/n₁ + 1/n₂ + … + 1/nₖ = (k − 2)/2
```

This equation has **21** solutions, but only **11** extend across the whole
plane with every vertex alike: the **3 regular** tilings `3⁶`, `4⁴` and `6³`
and the **8 semiregular (Archimedean)** tilings. Tessella includes all 11.

Every edge-to-edge tiling is also an infinite planar graph. Placing a vertex
in each tile and joining tiles that share an edge gives the **dual** tiling.
The duals of the 11 uniform tilings are the 11 **Laves** tilings. The uniform
tilings are *vertex-transitive* (every vertex looks the same); their duals
are *face-transitive* (every tile is congruent).

| Uniform tiling | Laves dual |
| --- | --- |
| Square `4.4.4.4` | Square (self-dual) |
| Triangular `3⁶` | Hexagonal `6³` |
| Trihexagonal `3.6.3.6` | Rhombille (60°/120° rhombi) |
| Snub square `3.3.4.3.4` | Cairo pentagonal |
| Truncated square `4.8.8` | Tetrakis square |

Relaxing the rules gives more families:

| Family | Rule | Count |
| --- | --- | --- |
| Regular | One regular polygon, all vertices alike | 3 |
| Semiregular (Archimedean) | Two or more regular polygons, all vertices alike | 8 |
| k-uniform | Regular polygons, `k` kinds of vertex | 20 (k = 2), 61 (k = 3), 151 (k = 4), 332 (k = 5) |
| Laves (duals) | Congruent, usually non-regular faces | 11 |
| Convex pentagons | One convex pentagon | 15 families (list completed in 2017) |
| Convex hexagons | One convex hexagon | 3 families |
| Triangles and quadrilaterals | Any single triangle or quadrilateral | Every one tiles |
| Convex polygons with 7+ sides | One shape | None tile |
| Wallpaper groups | Symmetry types of periodic patterns | 17 |
| Aperiodic tilings | Penrose, Ammann–Beenker, Hat, Spectre, … | Infinitely many |

## 6. Symmetry as group theory

A **group** is a set with an associative operation, an identity and inverses.
Tessella combines two kinds: additive groups that say *where* things are and
symmetry groups that say *how* they move.

| Concept | Where it appears in Tessella |
| --- | --- |
| Additive abelian group | Lattices `ℤ²` (periodic cells), `ℤ⁴` (Ammann–Beenker), `ℤ⁵` (Penrose) and E8 |
| Cyclic group `Cₙ` | Exact rotations by roots of unity: `ζ₈`, `ζ₁₀` and the order-30 E8 Coxeter element |
| Homomorphism | Projections from `ℤ⁴` to the page and hidden plane, which preserve addition |
| Quotient group | Phason shifts: shifting by an integer vector gives the same tiling |
| Galois group | `ζ₈ ↦ ζ₈³` (sending `√2 ↦ −√2`) turns the page projection into the hidden one |
| Non-abelian group and orbits | The E8 Weyl group, whose Coxeter element splits the 240 roots into rings |

- **Periodic tilings:** shifting a cell by `(i₁, j₁)` then `(i₂, j₂)` reaches
  cell `(i₁ + i₂, j₁ + j₂)`; `(0, 0)` is the identity and `(−i, −j)` undoes a
  shift. Proving that a periodic tiling covers the plane without overlaps says
  that translating one cell by every element of `ℤ²` partitions the plane.
- **Ammann–Beenker:** the page projection `Σ nⱼ ζ₈ʲ` and hidden projection
  `Σ nⱼ ζ₈³ʲ` are homomorphisms, so window margins are linear in the lattice
  point. The hidden map is the image of the page map under a Galois symmetry
  of `Φ₈(X) = X⁴ + 1`. Distinct window shifts form the 4-torus `ℝ⁴/ℤ⁴`.
- **Penrose:** the tenth roots of unity form the cyclic group `C₁₀`,
  generated by one `36°` turn; Tessella's P2 and P3 proofs cover every one of
  the ten exact rotation steps.
- **E8:** the Weyl group `W(E8)` has 696,729,600 elements and is generated by
  the 8 reflections in the simple roots. Their product, the **Coxeter
  element**, has order 30. Its powers split the 240 roots into 8 orbits of 30,
  which project to the 8 concentric rings in the Coxeter plane. Tessella's
  Lean proofs check that the Coxeter action permutes the roots and that one
  seed orbit has 30 distinct roots.

## 7. Order without repetition

**Spectra.** A periodic audio waveform is a sum of integer harmonics of one
fundamental frequency. A periodic tiling is the 2D version: two fundamental
wave vectors and their integer combinations. Two perpendicular waves
`cos x + cos y` peak on a square lattice; three waves `60°` apart peak on a
hexagonal one. Adding harmonics with chosen amplitudes and phases shapes
the pattern, much as additive synthesis turns a sine wave into a sawtooth.
The 2D Fourier transform of a periodic pattern, its *reciprocal lattice*, is
what X-ray diffraction shows: a grid of sharp **Bragg peaks**.

Mix two tones whose frequency ratio is irrational, such as `1 : φ`, and the
sum never repeats, yet its spectrum still has sharp peaks. This is
*quasiperiodicity*. Summing five plane waves `72°` apart gives a
never-repeating pattern with long-range order and 10-fold symmetry, and a
Penrose tiling's diffraction pattern is a starburst of sharp 10-fold peaks.

| 1D signal | 2D pattern | Spectrum |
| --- | --- | --- |
| Periodic wave | Periodic tiling | Sharp peaks on a regular grid |
| Quasiperiodic (irrational ratio) | Penrose, Ammann–Beenker | Sharp peaks densely filling the plane, no fundamental period |
| Noise | Random or amorphous | Diffuse, with no sharp peaks |

The analogy is intuition, not a construction of any particular tiling. The
non-repeating signal `cos x + cos φx` is a line of irrational slope through
the periodic 2D pattern `cos x + cos y`; Penrose tilings likewise slice a
periodic 5D lattice.

**Fibonacci from `φ² = φ + 1`.** In a 1D Penrose slice, Long and Short gaps
have lengths in ratio `φ`. Inflating by `φ` turns a Short into a Long
(`S → L`) and a Long (length `φ² = φ + 1`) into a Long plus a Short
(`L → LS`):

| Step | Word | Shorts | Longs | Tiles |
| --- | --- | --- | --- | --- |
| 1 | `S` | 1 | 0 | 1 |
| 2 | `L` | 0 | 1 | 1 |
| 3 | `LS` | 1 | 1 | 2 |
| 4 | `LSL` | 1 | 2 | 3 |
| 5 | `LSLLS` | 2 | 3 | 5 |
| 6 | `LSLLSLSL` | 3 | 5 | 8 |
| 7 | `LSLLSLSLLSLLS` | 5 | 8 | 13 |

Each word is the previous two glued together, so the counts follow the
Fibonacci recurrence and the ratio of Longs to Shorts tends to `φ`.

**Other irrational slopes.** In 1D cut-and-project, every irrational slope
gives a non-repeating *Sturmian* sequence of Longs and Shorts. The slope's
continued fraction controls how well-behaved it is:

- **Quadratic irrationals** (`φ = [1; 1, 1, …]`, `√2 = [1; 2, 2, …]`, `√3`)
  have eventually periodic continued fractions and give self-similar
  substitution rules. In 2D they enable 5/10-fold (Penrose), 8-fold
  (Ammann–Beenker) and 12-fold tilings.
- **Bounded partial quotients** lose self-similarity but keep *linear
  repetitivity*: every patch of size `r` reappears within distance `C·r`.
  `φ`, with all partial quotients `1`, gives the most uniform repetition.
- **Unbounded partial quotients** (such as `π`, `e` or Liouville numbers)
  still never repeat, but large partial quotients produce long stretches
  that look periodic before a single "glitch" breaks the cycle.

## 8. Tilings as graphs

Treating each tile as a node and shared edges or vertices as links turns a
tiling into a graph for coloring and simulation.

- **Coloring:** John Conway asked whether Penrose tilings can be colored with
  three colors so that neighbors differ. Sibley and Wagon (2000) proved this
  for rhomb tilings and Babilon (2001) for kites and darts.
- **Neighborhoods:** on a square grid every cell has 4 edge neighbors and 8
  edge-or-vertex neighbors. In a Penrose rhomb (P3) tiling every tile also
  has 4 edge neighbors. Vertices join 3 to 7 tiles, however, so
  edge-or-vertex neighborhoods vary in size.
- **Cellular automata:** Nick Owens and Susan Stepney (2010) studied Conway's
  Game of Life rules on Penrose rhomb tilings. Once a simulation reads only a
  tile's neighbor list, the same engine works on any tiling.

The [research notes](../docs/RESEARCH.md) collect further ideas, open
problems and research leads that have not yet been checked for this guide.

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

### E8 and higher-dimensional quasicrystals

A path from cut-and-project basics to the E8 → 4D icosian construction:

1. Quasicrystals and cut-and-project:
   [The Infinite Pattern That Never Repeats — Veritasium](https://www.youtube.com/watch?v=48sCx-wBs34)
   and
   [Generating Quasicrystals with the Cut and Project Method — HEGL](https://www.youtube.com/watch?v=hwMAOFb6yvA),
   which separates physical space, internal space and the acceptance window.
2. Quaternions and 4D rotations:
   [Visualizing quaternions — 3Blue1Brown](https://www.youtube.com/playlist?list=PLK3tVbHjIWOHIh41OlJM4o4vvHhHg73pu)
   and the interactive
   [explorable series by Ben Eater and 3Blue1Brown](https://eater.net/quaternions),
   useful for left and right multiplication by unit icosians.
3. The 600-cell and 120-cell:
   [Every Perfect 4D Shape Explained — ThoughtThrill](https://www.youtube.com/watch?v=fqJBWqUpA3I)
   and
   [Visualizing the 600-Cell — Dugan Hammock](https://www.youtube.com/watch?v=LMG-jvLoepE),
   which shows E8 projecting to two 600-cells scaled by `φ`.
4. The E8 lattice:
   [Something weird happens in dimension 8 — Aleph 0](https://www.youtube.com/watch?v=whNVIPiVl2o)
   and
   [Sphere packings in 8 dimensions — Richard Borcherds](https://www.youtube.com/watch?v=UKwHX3XFfcc).
5. E8 to 4D:
   [The E8 to 4D Quasicrystal — Fang Fang](https://www.youtube.com/watch?v=W9FUnww7Id8)
   walks through the Elser–Sloane construction. The channel also links E8 to
   speculative physics; focus on the geometry and projection.

### Articles and references

- [Penrose tiling (Wikipedia)](https://en.wikipedia.org/wiki/Penrose_tiling)
- [Girih tiles (Wikipedia)](https://en.wikipedia.org/wiki/Girih_tile)
- [M. C. Escher (Wikipedia)](https://en.wikipedia.org/wiki/M._C._Escher)
- [Cut-and-project construction from `ℤ⁵` (arXiv:1809.09188)](https://arxiv.org/html/1809.09188v1)
- [What are Penrose tilings and how do they relate to quasicrystals? (MathOverflow)](https://mathoverflow.net/questions/107116/what-are-penrose-tilings-and-how-do-they-relate-to-quasicrystals)
- [Simons Center for Geometry and Physics — Quasicrystals archive](https://scgp.stonybrook.edu/archives/17092)
- Wolfram MathWorld: [Plane Geometry](https://mathworld.wolfram.com/topics/PlaneGeometry.html),
  [Tiling](https://mathworld.wolfram.com/topics/Tiling.html) and
  [Nonperiodic Tilings](https://mathworld.wolfram.com/topics/NonperiodicTilings.html)
- [Group (mathematics) (Wikipedia)](https://en.wikipedia.org/wiki/Group_(mathematics))
- N. Owens and S. Stepney, *Investigations of Game of Life Cellular Automata
  Rules on Penrose Tilings* (2010)
