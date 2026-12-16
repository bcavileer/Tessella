import type { Chapter } from '../../../types';

export const phasons: Chapter = {
  title: 'Phasons',
  idea: 'Sliding the cut-and-project window rearranges a few tiles at a time while every patch of the old tiling still recurs.',
  body: [
    'The window from the previous chapter can be moved. Shift it slightly in the hidden plane and most lattice points stay inside, but a few near its edge drop out while others come in. On the page this appears as phason flips: three tiles that fill a small hexagon are swapped for three tiles that fill the same hexagon a different way.',
    'Use the two phason sliders in the figure. Move one a small step and look for the small patches that change; most of the picture stays fixed. Drag it further and the flips accumulate until large regions differ, but every finite patch of the new tiling also appears somewhere in the old one.',
    'Every slider position gives a valid tiling. Shifting the window by the hidden image of a lattice vector gives the same tiling, slid. Combining slides of the page with shifts of the window gives a four-dimensional torus of parameters: a typical point on it determines exactly one tiling, while points where the window boundary passes through a lattice image can correspond to more than one.',
  ],
  figure: {
    caption: 'Move one phason slider a small step and look for the few tiles that flip.',
    tiling: 'ammann-beenker',
    patternParams: { ammannConstruction: 'cut-and-project', phasonX: 0, phasonY: 0 },
    colorScheme: 'ocean',
    controls: ['phasonX', 'phasonY'],
  },
  fieldNote:
    'In physical quasicrystals, phason flips are local hops of atoms between nearby sites, and they show up as diffuse scattering around the sharp diffraction peaks.',
  proofBoundary: {
    proved:
      'Exact model: Lean proves that the accepted tiles cover the plane with disjoint interiors for every exactly represented window shift, and that no window margin is zero for any integer slider position, so the sliders never land on a boundary case.',
    open:
      'The torus of parameters and recurrence of patches are not formalised. Runtime correspondence: when export succeeds, the native path emits accepted faces in its computed integer query box; Float viewport-query completeness and coordinate accuracy are not proved.',
    leanLinks: [
      { label: 'Every shift tiles the plane', path: 'Tessella/Proofs/Tilings/AmmannBeenker/Polygon.lean', theorem: 'accepted_faces_polygons_tile_plane' },
      { label: 'Slider positions avoid the boundary', path: 'Tessella/Proofs/Tilings/AmmannBeenker/Window.lean', theorem: 'slider_margins_nonsingular' },
      { label: 'Successful exports render accepted faces in the query box', path: 'Tessella/Proofs/Runtime/AmmannBeenker/Window.lean', theorem: 'native_renders_accepted_faces' },
    ],
  },
};
