import type { Chapter } from '../../../types';
import { DE_BRUIJN_PENROSE_I, DE_BRUIJN_PENROSE_II } from '@/content/references';

export const slicingAHigherDimensionalGrid: Chapter = {
  title: 'Slicing a higher-dimensional grid',
  idea: 'An aperiodic tiling can be cut from a periodic grid in four dimensions and projected flat onto the page.',
  body: [
    'Start with the four-dimensional integer grid: every point (n₀, n₁, n₂, n₃) with whole-number coordinates. Map each point to the plane by n₀ + n₁ζ + n₂ζ² + n₃ζ³, where ζ is the unit step at 45°. That map alone would smear the grid densely across the page, so it is paired with a second, hidden map that uses ζ³ in place of ζ.',
    'Keep only the points whose hidden image lands inside a fixed regular octagon, the window. Their page images are the vertices of the Ammann–Beenker tiling, and joining neighbours gives squares and 45° rhombi with unit edges. Nothing about the four-dimensional grid is irregular; the aperiodicity comes entirely from slicing it at an irrational angle.',
    'The figure uses that cut-and-project construction. The construction control switches to the multigrid method, which draws four families of parallel lines and places a tile at each crossing. Both methods build tilings of the same squares and rhombi; coverage and runtime results for the two constructions are separate. The exact arithmetic behind the construction is developed in [[proof-and-verification/exact-numbers|the exact-number model]].',
  ],
  figure: {
    caption: 'Ammann–Beenker by cut and project. Switch construction to multigrid: same squares and rhombi, a different recipe.',
    tiling: 'ammann-beenker',
    patternParams: { ammannConstruction: 'cut-and-project', phasonX: 0, phasonY: 0 },
    colorScheme: 'forest',
    controls: ['ammannConstruction'],
  },
  fieldNote:
    'In 1981 Nicolaas de Bruijn showed that Penrose tilings arise both from five families of parallel lines and from projecting a five-dimensional grid.',
  sources: [DE_BRUIJN_PENROSE_I, DE_BRUIJN_PENROSE_II],
  proofBoundary: {
    proved:
      'Exact model: Lean proves that the accepted cut-and-project tiles cover the plane with disjoint interiors for every exact Zeta8 shift. Slider coordinates encode integer coefficients scaled by 1/10000; for nonsingular shifts, acceptance is exactly membership of the hidden image in the open window.',
    open:
      'Lean does not prove that the two constructions give the same tiling. Runtime correspondence: on success, cut-and-project export renders exactly the accepted faces in the computed integer query box; this does not prove that the Float query contains every tile needed by the viewport. The multigrid theorem covers rendering generated tiles, not Float grid selection.',
    leanLinks: [
      { label: 'Accepted tiles fill the plane', path: 'Tessella/Proofs/Tilings/AmmannBeenker/Polygon.lean', theorem: 'accepted_faces_polygons_tile_plane' },
      { label: 'Nonsingular acceptance is window interior membership', path: 'Tessella/Proofs/Tilings/AmmannBeenker/Geometry.lean', theorem: 'accepted_iff_mem_interior' },
      { label: 'Cut-and-project export matches', path: 'Tessella/Proofs/Runtime/AmmannBeenker/Window.lean', theorem: 'native_renders_accepted_faces' },
      { label: 'Multigrid export matches', path: 'Tessella/Proofs/Runtime/AmmannBeenker/Multigrid.lean', theorem: 'native_renders_generated_tiles' },
    ],
  },
};
