# Tessella tome outline

*As of 13 December 2026*

The tome answers one question: how do simple local rules produce patterns that cover the whole plane? It is organised as six planes, each a surface with its own rules, from the flat plane of a tiled floor to slices of higher-dimensional grids. The planes hold 46 chapters.

This file has two parts:

- **Part A, the outline:** the planes and chapter titles at a glance.
- **Part B, the content:** each chapter written out.

---

# Part A · Outline

## Plane 1 · Symmetry

- 1.1 Moves that change nothing
- 1.2 Clock turns
- 1.3 Border patterns
- 1.4 The 17 wallpaper groups
- 1.5 Mirror images
- 1.6 Why only 2, 3, 4 and 6
- 1.7 Symmetry in colour

## Plane 2 · Building tilings

- 2.1 The 360° rule
- 2.2 Reading vertex codes
- 2.3 Sorting the eleven
- 2.4 Dual tilings
- 2.5 Mixing corner types
- 2.6 Shapes that tile on their own
- 2.7 Curved planes
- 2.8 Tiles you can hold

## Plane 3 · Order without repetition

- 3.1 Pentagons don't fit
- 3.2 Growing by subdivision
- 3.3 Kites, darts, rhombi and matching rules
- 3.4 Slicing a higher-dimensional grid
- 3.5 Phasons
- 3.6 The silver ratio
- 3.7 Hearing a pattern
- 3.8 Quasicrystals
- 3.9 One tile is enough
- 3.10 Tiles that compute

## Plane 4 · Tilings that move

- 4.0 Who are my neighbours?
- 4.1 Game of Life
- 4.2 Rules for uneven neighbourhoods
- 4.3 Langton's Ant
- 4.4 Waves and reaction-diffusion
- 4.5 Three colours for Penrose
- 4.6 Morphing into the dual
- 4.7 Hinged tilings
- 4.8 The endless zoom
- 4.9 Turning and colour waves
- 4.10 Random tilings

## Plane 5 · Packing and higher dimensions

- 5.1 Coins on a table
- 5.2 Kissing numbers
- 5.3 E8, the miracle lattice
- 5.4 Shadows of eight dimensions
- 5.5 Viazovska's magic function

## Plane 6 · Proof and mystery

- 6.1 What a proof checker does
- 6.2 What Tessella has proved
- 6.3 Exact numbers
- 6.4 Machine proofs in history
- 6.5 Still unsolved

---

# Part B · Content

Every chapter has the same shape:

- **The idea**, in plain words.
- **You do:** the one thing the reader tries that a book cannot ask of them.
- **Field note:** who found it, and when.
- **In Tessella:** what the app shows and proves today, with the roadmap item where work remains.

Status key: **Idea** (not started), **Planned** (on the roadmap), **Partial** (the app or proof exists, the lesson does not), **Ready** (the lesson exists).

One rule governs the order of work: no feature ships until a chapter explains it in plain words.

## Plane 1 · Symmetry

A symmetry is a move that leaves a pattern looking exactly the same, and the moves of any pattern always form a group. This plane builds that idea from one square up to all 17 ways a pattern can repeat.

### 1.1 Moves that change nothing

*Status: Ready · View: square tiling*

A square has exactly eight moves that leave it looking the same: four turns and four flips. Any two of them in a row equal one of the eight, every move can be undone, and doing nothing counts. Those rules are the whole definition of a group.

- **You do:** turn and flip a square with coloured corners, fill in the "this then that" table, and discover that the order of moves matters.
- **Field note:** Évariste Galois first called such a collection a group around 1830. Arthur Cayley described groups by their tables in 1854, so the table is called a Cayley table.
- **In Tessella:** notebook lesson 1.

### 1.2 Clock turns

*Status: Ready · View: square, hexagon, Ammann–Beenker, Penrose*

Take only the four turns and they combine among themselves without ever producing a flip: a smaller group inside the larger one. It behaves like a clock with four hours. A hexagon has a six-hour clock, Ammann–Beenker eight, Penrose ten.

- **You do:** step a shape around its clock and find, for any position, how many steps bring it home.
- **Field note:** Carl Friedrich Gauss set out clock arithmetic in 1801.
- **In Tessella:** notebook lesson 2. The Penrose generator turns in exact 36° steps, a ten-hour clock.

### 1.3 Border patterns

*Status: Idea · View: a new strip view*

Every rigid motion of the plane is one of four kinds: a slide, a turn, a flip, or a glide (a flip followed by a slide along the mirror). Patterns that repeat along a strip, like a border, combine these in exactly seven ways.

- **You do:** build a border by choosing motions, then sort real borders into the seven families.
- **Field note:** all seven border patterns appear on pottery and textiles across cultures, long before anyone counted them.
- **In Tessella:** not yet built.

### 1.4 The 17 wallpaper groups

*Status: Planned (roadmap 4.2, moved earlier) · View: overlay on all 11 periodic tilings*

A pattern that repeats in two directions can combine slides, turns, flips and glides in exactly 17 ways. Drawing the turn centres, mirror lines and glide lines over a real tiling shows which of the 17 it belongs to.

- **You do:** switch on the overlay and tap a turn centre to watch the tiling spin into itself.
- **Field note:** Evgraf Fedorov proved there are exactly 17 in 1891. George Pólya's 1924 paper on them later inspired M. C. Escher.
- **In Tessella:** a wallpaper-group overlay.

### 1.5 Mirror images

*Status: Partial · View: snub hexagonal, snub square*

Some patterns differ from their mirror image: no slide or turn makes the two match. Of the 11 uniform tilings, only snub hexagonal is like this. Its group, p6, has turns but no mirrors.

- **You do:** drag a mirrored copy over the snub hexagonal tiling and try to make it fit.
- **Field note:** Louis Pasteur found in 1848 that crystals and molecules can also come in left- and right-handed forms.
- **In Tessella:** notebook lesson 3. Two labels need fixing before teaching from the app: elongated triangular is listed as pmm (references give cmm), and snub square offers a mirror option, although its group, p4g, already contains reflections.

### 1.6 Why only 2, 3, 4 and 6

*Status: Idea · View: any periodic tiling, rotated*

A pattern that repeats on a grid can only have 2-, 3-, 4- or 6-fold turns. A 5-fold turn would force grid points ever closer together, which a grid cannot allow. This is the crystallographic restriction.

- **You do:** try to build a repeating pattern with a 5-fold turn and watch the gaps open.
- **Field note:** Auguste Bravais classified the grids that crystals can sit on in 1848.
- **In Tessella:** not yet built.

### 1.7 Symmetry in colour

*Status: Idea (roadmap 2.3) · View: colour schemes on periodic tilings*

Colouring tiles can remove symmetries a pattern had. A move that swaps two colours everywhere can still count as a symmetry of a coloured pattern, which gives colour groups.

- **You do:** recolour a tiling and watch turn centres and mirror lines disappear from the overlay.
- **Field note:** Escher's two-colour prints are colour-group patterns, made before the theory was widely known.
- **In Tessella:** colour schemes exist; a symmetry overlay for them does not.

## Plane 2 · Building tilings

One local rule, that the corners meeting at a point add up to 360°, decides which tilings can exist. This plane follows that rule from regular polygons to single odd-shaped tiles, curved planes and real tiles in the hand.

### 2.1 The 360° rule

*Status: Partial (roadmap 0.1, done) · View: all 11 uniform tilings*

Regular polygons can fit around a point in 21 ways, but only 11 of them can repeat the same corner across the whole plane.

- **You do:** drop polygons around a point until the angles close, then extend each arrangement outward and see which ones jam.
- **Field note:** Johannes Kepler catalogued these tilings in *Harmonices Mundi* in 1619.
- **In Tessella:** all 11 uniform tilings, each with a Lean proof that it covers the plane with no gaps and no overlaps.

### 2.2 Reading vertex codes

*Status: Partial · View: atlas About panel*

A short code names a tiling by listing the shapes met going round one corner. 3.4.6.4 means triangle, square, hexagon, square. The order matters: the same four shapes in a different order make a different corner.

- **You do:** trace a corner on any tiling and write its code, then build a tiling from a code.
- **Field note:** the order matters: 3.4.6.4 and 3.4.4.6 use the same four shapes, but only the first repeats at every corner of a tiling.
- **In Tessella:** the atlas shows each tiling's code and explains it in About.

### 2.3 Sorting the eleven

*Status: Ready · View: notebook lesson 4*

The 11 uniform tilings fall into just five of the 17 symmetry families. Six of them share the most symmetric family, p6m.

- **You do:** place each tiling in its family, then check the answer against the overlay.
- **Field note:** John Conway's orbifold notation (such as *632) names each family by the turns and mirrors a reader can actually see.
- **In Tessella:** notebook lesson 4.

### 2.4 Dual tilings

*Status: Planned (roadmap 2.2) · View: dual overlay*

Put a dot in the middle of every tile and join dots whose tiles share an edge, and a new tiling appears. Every tile in it is the same shape, the reverse of the uniform tilings, where every corner is the same.

- **You do:** draw the dual of a tiling and compare the two.
- **Field note:** the duals are named Laves tilings after the crystallographer Fritz Laves. One of them, the Cairo pentagonal tiling, is named for its use on Cairo's streets.
- **In Tessella:** needs the neighbour map first (roadmap 2.1).

### 2.5 Mixing corner types

*Status: Idea (roadmap 4.2) · View: new catalogue entries*

Allow two, three or more different kinds of corner, and the number of tilings grows quickly. These are the k-uniform tilings.

- **You do:** combine two corner types and see which mixes close up across the plane.
- **Field note:** reference notes give 20 tilings with two corner types, 61 with three, 151 with four and 332 with five; these counts need checking.
- **In Tessella:** not yet built.

### 2.6 Shapes that tile on their own

*Status: Idea (roadmap 4.2) · View: new single-tile mode*

Drop the rule that tiles be regular, and every triangle and every four-sided shape tiles the plane, but only some pentagons and hexagons do. Bending a tile's edges in matching pairs turns it into a bird or a fish, as Escher did.

- **You do:** drag a tile's corners while it keeps tiling; bend one edge and watch its partner bend to match.
- **Field note:** Marjorie Rice, an amateur with no formal training, found four new pentagon types in the 1970s. The full list of 15 is reported complete since 2017.
- **In Tessella:** not yet built.

### 2.7 Curved planes

*Status: Idea (roadmap 4.2) · View: a disk view of the hyperbolic plane*

If the corners at a point add up to less than 360°, the tiles fold up into a ball, like a soccer ball or a die. If they add up to more, the surface ruffles into a hyperbolic plane, with room for ever more tiles towards its edge.

- **You do:** add one more triangle at every corner than a flat plane allows and watch the surface curve away.
- **Field note:** a figure by the geometer H. S. M. Coxeter inspired Escher's *Circle Limit I* in 1958.
- **In Tessella:** not yet built.

### 2.8 Tiles you can hold

*Status: Idea (roadmap 4.3) · View: SVG and future mesh export*

Exported geometry can become laser-cut or 3D-printed tiles. Holding real kites and darts teaches the matching rules in a way no screen can.

- **You do:** print or cut a set of tiles and build a patch on the table.
- **Field note:** *tessella* is Latin for a small mosaic tile.
- **In Tessella:** SVG export exists; fabrication-ready output is roadmap 4.3.

## Plane 3 · Order without repetition

Some tilings fill the plane in perfect order yet never repeat. This plane explains how, and it is where Tessella's proofs are strongest: Lean proves that both the 5D Penrose and the 4D Ammann–Beenker slice constructions cover the plane with no gaps and no overlaps, for every exact shift.

### 3.1 Pentagons don't fit

*Status: Partial · View: learning guide, Penrose P1*

Regular pentagons have 108° corners, which never add up to 360°, so they always leave gaps. Plane 1 showed why no repeating pattern can have 5-fold turns at all. The only way out is to give up repeating.

- **You do:** try to tile with pentagons and fill the gaps with other shapes until something works.
- **Field note:** Kepler tried this in 1619. Persian artisans built near-Penrose girih patterns, such as the Darb-i Imam shrine in Isfahan (1453), without any theory of them.
- **In Tessella:** the learning guide, and Penrose P1, which uses pentagons, stars, boats and diamonds.

### 3.2 Growing by subdivision

*Status: Partial (roadmap 1.3) · View: Penrose P2 and P3, detail slider*

Cut each tile into smaller copies of the same few shapes, scale up, and repeat forever. The scale factor is the golden ratio, about 1.618.

- **You do:** raise the detail level and follow one kite through three generations.
- **Field note:** Roger Penrose found his tiles in 1974, and Martin Gardner's column made them famous in 1977.
- **In Tessella:** exact P2 and P3 generators; Lean proves their subdivision steps.

### 3.3 Kites, darts, rhombi and matching rules

*Status: Planned (roadmap 1.3) · View: Penrose P1, P2, P3*

Markings on the tile edges, the matching rules, say which edges may touch. They are what force a Penrose tiling never to repeat.

- **You do:** place tiles by hand under the matching rules and find where you get stuck.
- **Field note:** Penrose's tiles come in three sets: P1 (pentagons, stars, boats, diamonds), P2 (kites and darts) and P3 (rhombi).
- **In Tessella:** matching rules and non-repetition are not yet proved.

### 3.4 Slicing a higher-dimensional grid

*Status: Partial (roadmap 3.2) · View: Ammann–Beenker slice (the default); Penrose slice not yet in the app*

A Penrose tiling is a slanted slice through a perfectly regular grid of cubes in five dimensions, flattened onto the page. Ammann–Beenker is the same idea from four dimensions.

- **You do:** watch a slanted line cut through a square grid in 2D, then see the same idea one level up.
- **Field note:** Nicolaas de Bruijn worked out this slicing picture of Penrose tilings in 1981.
- **In Tessella:** Ammann–Beenker uses the 4D slice by default. The 5D Penrose proof is done but not yet in the app.

### 3.5 Phasons

*Status: Partial (roadmap 3.2) · View: Ammann–Beenker phason sliders*

Sliding the slice sideways flips small groups of tiles while the rest stays put. These local flips are called phasons.

- **You do:** move the phason sliders and watch tiles flip in place.
- **Field note:** physicists use phason flips to describe how atoms rearrange inside real quasicrystals.
- **In Tessella:** two phason sliders on Ammann–Beenker; every slider shift is proved to avoid ambiguous boundary cases.

### 3.6 The silver ratio

*Status: Partial · View: Ammann–Beenker*

Ammann–Beenker tilings use squares and 45° rhombi in an 8-fold order governed by the silver ratio, 1 + √2, in place of the golden one.

- **You do:** find the eight-pointed stars and measure how their sizes grow.
- **Field note:** Robert Ammann, an amateur, found these tiles in the 1970s, and F. P. M. Beenker studied them independently in 1982.
- **In Tessella:** exact tiles over the 8-fold number system, with whole-plane coverage proved for the slice construction.

### 3.7 Hearing a pattern

*Status: Idea (roadmap 3.4) · View: a new scattering view*

Shine a beam through an orderly pattern and it scatters into sharp spots, much as a musical chord shows sharp peaks in a sound spectrum. Random patterns give only a blur. Non-repeating tilings still give sharp spots.

- **You do:** compare the scattering pictures of a square tiling, a Penrose patch and random dots side by side.
- **Field note:** a tone mixed with one whose pitch is the golden ratio higher never repeats, yet its spectrum stays sharp. This is the sound version of a quasicrystal.
- **In Tessella:** not yet built. A finite patch shows sharp-looking spots, not a proof of them.

### 3.8 Quasicrystals

*Status: Partial · View: learning guide*

Real materials can be ordered without repeating. Their atoms follow patterns much like Penrose tilings.

- **You do:** compare a real quasicrystal scattering photo with the one from a Penrose patch.
- **Field note:** Dan Shechtman saw sharp 10-fold scattering from an aluminium–manganese alloy in 1982, discovering quasicrystals; it won the 2011 Nobel Prize in Chemistry.
- **In Tessella:** the learning guide.

### 3.9 One tile is enough

*Status: Planned (roadmap 3.1) · View: a new single-tile mode*

For decades every set of tiles that forced non-repetition needed at least two shapes. In 2023 a single tile, the hat, was shown to do it alone, followed by the spectre, which needs no mirror-image copies.

- **You do:** lay hat tiles and find that they never settle into a repeat.
- **Field note:** David Smith, an amateur, found the hat; he proved it with Joseph Myers, Craig Kaplan and Chaim Goodman-Strauss.
- **In Tessella:** not yet built.

### 3.10 Tiles that compute

*Status: Idea · View: a new coloured-edge tile mode*

Square tiles with coloured edges, where only matching colours may touch, can imitate any computer program. That is how the first tile sets that never repeat were found. This chapter bridges to Plane 4.

- **You do:** solve small coloured-edge puzzles, then watch a tiling carry out a simple calculation.
- **Field note:** Hao Wang posed the coloured-tile question in 1961, and Robert Berger answered it in 1966.
- **In Tessella:** not yet built.

## Plane 4 · Tilings that move

Once each tile knows its neighbours, a tiling becomes a place where things live, spread and change. Game of Life is the centrepiece, and almost every chapter here needs a map of which tiles touch which (roadmap 2.1).

### 4.0 Who are my neighbours?

*Status: Planned (roadmap 2.1) · View: neighbour-map overlay*

A tile's neighbours can be the tiles that share an edge with it, or also those that only touch at a corner. On squares every tile has the same count; on a Penrose tiling the count varies, and that choice changes everything that follows.

- **You do:** tap a tile and see its neighbours light up, switching between edge and corner neighbours.
- **Field note:** treating a tiling as dots and lines is graph theory, which began with Leonhard Euler's bridges of Königsberg in 1736.
- **In Tessella:** every other chapter in this plane builds on it.

### 4.1 Game of Life

*Status: Planned (roadmap 2.3) · View: Life mode on any tiling*

Each tile is alive or dead, and a simple rule about its living neighbours decides the next generation. On squares, small patterns called gliders travel forever.

- **You do:** draw a starting pattern and run it on squares, then hexagons, then Penrose rhombi.
- **Field note:** John Conway invented the Game of Life in 1970, and Martin Gardner's column spread it worldwide.
- **In Tessella:** not yet built. What happens to gliders on Penrose is tested in the app before the chapter states it.

### 4.2 Rules for uneven neighbourhoods

*Status: Idea (roadmap 2.3) · View: rule editor*

When tiles have different numbers of neighbours, a rule based on the fraction of living neighbours, or on two rings of neighbours, can work better than a fixed count. Other rules give very different worlds.

- **You do:** edit the rule and compare how long patterns survive.
- **Field note:** Brian Silverman's Brian's Brain adds a third, dying state and fills the screen with moving sparks.
- **In Tessella:** not yet built.

### 4.3 Langton's Ant

*Status: Planned (roadmap 2.3) · View: ant mode*

A one-rule walker wanders in chaos on squares for about 10,000 steps, then suddenly builds a straight, repeating highway. What it does on a Penrose tiling is a question to test.

- **You do:** release an ant on squares and on Penrose and compare its paths.
- **Field note:** Chris Langton introduced the ant in 1986.
- **In Tessella:** not yet built.

### 4.4 Waves and reaction-diffusion

*Status: Planned (roadmap 2.3) · View: field mode*

Ripples and chemical spots spread across a tiling from tile to tile. A non-repeating tiling has no favourite direction to bend them.

- **You do:** drop a ripple on squares and on Penrose and compare its shape.
- **Field note:** Alan Turing explained animal spots and stripes with reacting, spreading chemicals in 1952.
- **In Tessella:** not yet built. Claims about evenness of spread are tested first.

### 4.5 Three colours for Penrose

*Status: Planned (roadmap 2.3) · View: colouring mode*

Can every Penrose tiling be coloured with three colours so that no two neighbouring tiles match? John Conway asked, and the answer is yes for the rhombi and for the kites and darts.

- **You do:** colour a patch by hand, then watch an algorithm finish it.
- **Field note:** Thomas Sibley and Stan Wagon proved the rhombus case in 2000, and Babilon the kite-and-dart case in 2001; McClure later found an algorithm that appears to work for all three tile sets.
- **In Tessella:** not yet built. The result is checked against every neighbour pair.

### 4.6 Morphing into the dual

*Status: Planned (roadmap 2.2) · View: morph slider*

Shrink every tile while its dual grows in the gaps, with no gaps at any moment, and one tiling turns smoothly into the other.

- **You do:** drag the slider between a tiling and its dual.
- **Field note:** squares are their own dual; triangles and hexagons are each other's.
- **In Tessella:** not yet built. The morph has to be shown gap-free along its whole range.

### 4.7 Hinged tilings

*Status: Idea (roadmap 4.2) · View: hinge mode*

Pin tiles together only at their corners and they can swing open into new patterns, then close again.

- **You do:** pull a hinged sheet of squares open into diamonds and back.
- **Field note:** hinged sheets that widen in every direction when stretched are studied as materials called auxetics.
- **In Tessella:** not yet built.

### 4.8 The endless zoom

*Status: Idea (roadmap 4.2) · View: substitution zoom*

Zoom in by the golden ratio while each tile splits into the next generation, and the view never ends.

- **You do:** ride the zoom and try to tell one level from the next.
- **Field note:** this works because every Penrose tile contains smaller copies of the same tiles.
- **In Tessella:** not yet built.

### 4.9 Turning and colour waves

*Status: Partial (roadmap 4.2) · View: existing motion controls*

Rotation and colour animation make a tiling's structure visible as it moves, including a fibre-optic shimmer.

- **You do:** set rotation and colour speeds and watch which tiles light up together.
- **Field note:** colour waves that travel tile by tile show the same neighbour structure Life and waves use.
- **In Tessella:** rotation and colour animation exist today.

### 4.10 Random tilings

*Status: Idea · View: a new domino mode*

Fill an Aztec diamond shape with dominoes at random and something strange appears: the corners freeze into neat brickwork, while inside a circle the dominoes stay random.

- **You do:** generate random domino tilings of growing size and watch the circle form.
- **Field note:** William Jockusch, James Propp and Peter Shor proved this arctic circle theorem in 1995.
- **In Tessella:** not yet built.

## Plane 5 · Packing and higher dimensions

The finale climbs from coins on a table to spheres in eight dimensions, where one pattern, E8, turns out to be perfect. The Colab notebook already holds most of this material.

### 5.1 Coins on a table

*Status: Planned (roadmap 3.4) · View: circle overlay on square and hexagonal tilings*

Coins on a square grid cover about 78.5% of a table; on a hexagonal grid, about 90.7%, the best possible.

- **You do:** switch on circles over the square and hexagonal tilings and compare how much space each wastes.
- **Field note:** Kepler guessed in 1611 that the grocer's stack of oranges is the best packing in space. Thomas Hales proved it in 1998, and the proof was checked in full by computer in 2014.
- **In Tessella:** not yet built.

### 5.2 Kissing numbers

*Status: Idea (roadmap 3.4) · View: circle overlay, then E8*

How many equal balls can touch one ball at once? Six in the plane, twelve in space, and 240 in eight dimensions.

- **You do:** add touching circles around one circle until no more fit.
- **Field note:** Isaac Newton and David Gregory argued in 1694 over whether the answer in space is 12 or 13; it was proved to be 12 in 1953.
- **In Tessella:** not yet built.

### 5.3 E8, the miracle lattice

*Status: Partial (roadmap 3.3) · View: the /e8 page*

In eight dimensions, a checkerboard grid of spheres has holes exactly big enough to hold a second, shifted copy of itself. The result, E8, gives every sphere 240 touching neighbours.

- **You do:** explore the 240 neighbours, lit by ring.
- **Field note:** Thorold Gosset, a lawyer, described its 240-point shape in 1900.
- **In Tessella:** the /e8 page, with Lean proofs of the 240 neighbours and their 6,720 connecting lines.

### 5.4 Shadows of eight dimensions

*Status: Partial (roadmap 3.3) · View: the /e8 page, plane rotation*

Flatten E8's 240 neighbours onto the right flat page and they fall into eight rings of 30 points. Tilt the page and the rings change shape.

- **You do:** turn the eight-dimensional pattern and watch its shadow change.
- **Field note:** this special page is called the Coxeter plane, after H. S. M. Coxeter.
- **In Tessella:** a first version of the /e8 page; interactive rotation is still to come.

### 5.5 Viazovska's magic function

*Status: Idea (roadmap 3.5) · View: function explorer*

Showing E8 is the best packing in eight dimensions needs a special function that is zero at exactly the right distances. Maryna Viazovska built it from classical functions with deep symmetries of their own.

- **You do:** scrub along her function and see it touch zero at every distance where E8's spheres sit.
- **Field note:** Viazovska's 2016 proof won the 2022 Fields Medal. One week later, she and four colleagues solved 24 dimensions the same way.
- **In Tessella:** not yet built. The explorer is a picture of the proof, not a proof.

## Plane 6 · Proof and mystery

The last plane steps back to ask how anyone knows these things are true forever, what Tessella has proved, and which simple-sounding tiling questions nobody has answered yet.

### 6.1 What a proof checker does

*Status: Idea (roadmap 1.5) · View: proofs/README*

A proof checker such as Lean accepts a claim only when every step follows from a tiny set of basic rules, so nothing rests on trust.

- **You do:** step through a short proof and watch the checker accept or reject each line.
- **Field note:** Tessella's automated checks confirm on every change that its headline theorems rest only on Lean's three standard axioms.
- **In Tessella:** the proofs in the repository.

### 6.2 What Tessella has proved

*Status: Partial (roadmap 0.2, done) · View: About and Inspector proof notes*

For each tiling, the app shows what is proved, what is only tested, and what is still open, with a link to each theorem.

- **You do:** tap any tile to see what is proved about it.
- **Field note:** proofs cover exact mathematical models; the conversion to screen decimals is tested, not proved.
- **In Tessella:** proof notes in About and Inspector.

### 6.3 Exact numbers

*Status: Partial · View: learning guide*

Tessella writes points in its exact models with whole numbers built from roots of unity, never rounded decimals, so subdivision never drifts and proofs hold at any zoom.

- **You do:** subdivide a tile many times with rounded decimals and with exact numbers, and compare where the corners land.
- **Field note:** Gauss used roots of unity in 1796 to show that a regular 17-sided polygon can be drawn with ruler and compass.
- **In Tessella:** exact number systems for Penrose, Ammann–Beenker and the periodic tilings.

### 6.4 Machine proofs in history

*Status: Idea · View: a field-notes timeline*

Some landmark results were too big for any person to check by hand. Computers first helped, then took over the checking itself.

- **You do:** walk a timeline of machine proofs and open the statement each one settled.
- **Field note:** the four colour theorem (Appel and Haken, 1976) needed a computer. Hales' sphere-packing proof was checked in full in 2014. A Lean proof of the Riemann Hypothesis was released on 20 November 2026 and certified by the Lean and Mathlib communities, though it has not yet been refereed.
- **In Tessella:** not yet built.

### 6.5 Still unsolved

*Status: Planned (roadmap 4.5) · View: bounded experiments*

Tiling still holds questions a child can understand and no one can answer. How many rings of copies can surround a tile that cannot tile the plane? Can a single convex tile force non-repetition? How many colours does the plane need so that points one unit apart always differ?

- **You do:** build rings around awkward tiles and see how far you get before you are stuck.
- **Field note:** in 2018 Aubrey de Grey, an amateur, showed the plane needs at least five colours; the answer is 5, 6 or 7.
- **In Tessella:** not yet built. A finite search never settles an infinite question.

## Build order

The neighbour map (roadmap 2.1) should come next, because Plane 4 and chapter 2.4 cannot start without it. The four tracks share no other dependencies, so each can move at its own pace.

| Track | Done | Next | Then |
| --- | --- | --- | --- |
| Symmetry first | — | Fix two symmetry labels | Wallpaper-group overlay, then Planes 1 and 2 |
| Make it move | — | Neighbour map (2.1) | Life, colouring and duals (2.2, 2.3), then Plane 4 |
| Slices of higher-dimensional grids | 5D Penrose and 4D Ammann–Beenker proofs | Penrose slice in the app (3.2) | Plane 3 |
| Packing and E8 | E8 explorer first version | Circle-packing overlay (3.4) | Plane 5 |

Plane 6 runs alongside all four: chapter 6.2 grows each time a proof lands, and 6.5 waits until the rest of the tome is in place.

## Facts to check before publishing

Every number, date and name in a field note is checked against a primary source before it reaches readers.

| Claim | Chapter | Check |
| --- | --- | --- |
| Snub hexagonal is the only uniform tiling with no mirror symmetry; snub square is p4g | 1.5 | Checked |
| Elongated triangular tiling is cmm, not pmm | 1.5 | Checked |
| Riemann Hypothesis: released in Lean on 20 November 2026, certified by the Lean FRO and Mathlib Initiative, not yet refereed | 6.4 | Checked |
| 21 corner arrangements, of which 11 tile the plane; Kepler, 1619 | 2.1 | To check |
| 20, 61, 151 and 332 k-uniform tilings for two to five corner types | 2.5 | To check |
| Fedorov proved 17 wallpaper groups in 1891; Pólya's 1924 paper inspired Escher | 1.4 | To check |
| Marjorie Rice found four pentagon types; the list of 15 is complete since 2017 | 2.6 | To check |
| Darb-i Imam shrine, Isfahan, 1453, shows near-Penrose girih | 3.1 | To check |
| Ammann found his tiles in the 1970s; Beenker, 1982 | 3.6 | To check |
| Wang 1961, Berger 1966; the hat was found by David Smith and proved with Myers, Kaplan and Goodman-Strauss | 3.9, 3.10 | To check |
| Penrose Life (Owens and Stepney, 2010): rhombs have 8 to 11 corner neighbours; gliders cannot travel forever | 4.1, 4.2 | To check |
| Langton's Ant builds its highway after about 10,000 steps; it forms no highway on Penrose | 4.3 | To check |
| Sibley and Wagon (2000) and Babilon (2001) three-colour Penrose tilings | 4.5 | To check |
| Arctic circle theorem: Jockusch, Propp and Shor, 1995 | 4.10 | To check |
| Newton–Gregory debate, 1694; kissing number 12 proved in 1953 | 5.2 | To check |
| Gosset described E8's 240-point shape in 1900 | 5.3 | To check |
| Heesch record of 6 (Bašić, 2020); Kobon n = 10 gap of 25 versus 26 | 6.5 | To check |
| de Grey, 2018: the plane needs 5, 6 or 7 colours | 6.5 | To check |
