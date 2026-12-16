import type { Chapter } from '../../../types';

export const symmetryInColour: Chapter = {
  title: 'Symmetry in colour',
  idea: 'Colouring a tiling can remove symmetries, or turn them into motions that swap colours consistently.',
  body: [
    'Six equilateral triangles meet at each corner of the triangle grid, half pointing up and half pointing down. Without colour, a 60° turn about a corner is a symmetry: it carries each triangle onto its neighbour. In the figure, up-triangles and down-triangles have different colours, and that turn now sends every up-triangle to a down-triangle.',
    'Turn the figure to 60° and the colours trade places: whatever point the turn is about, every triangle that pointed up now points down. Turn to 120° and every upward triangle still points up and keeps its colour. The colouring keeps the 120° turns and loses the 60° turns as ordinary symmetries, but each 60° turn still swaps the two colours consistently everywhere. That is a colour symmetry.',
    'Try the colour scheme control too. Changing the palette changes the paint but not the rule: triangles are coloured by direction, so the 120° turns preserve colour whatever the palette. Colouring by direction is a choice Tessella makes, and a different rule would keep different symmetries.',
  ],
  figure: {
    caption: 'Up- and down-triangles take different colours. A 60° turn swaps them; a 120° turn keeps every colour.',
    tiling: 'triangular',
    patternParams: { triangleType: 'equilateral' },
    rotation: 0,
    colorScheme: 'pastel',
    zoomLevel: 1.5,
    controls: ['rotation', 'colorScheme'],
  },
  fieldNote:
    'M. C. Escher filled notebooks with periodic drawings in which each symmetry either kept every colour or permuted the colours in the same way everywhere.',
  proofBoundary: {
    proved:
      'Exact model: in plain terms, Lean checks that each of the triangular tiling’s twelve turns and flips, paired with a slide where needed, carries its uncoloured tiles exactly onto themselves. Precisely, Lean proves that the equilateral triangular specification has a faithful linear representation of the dihedral group D6 in which every element is the linear part of a checked tiling symmetry. Those symmetries act on uncoloured tiles.',
    open:
      'Colour is not part of the Lean model, so which turns keep or swap colours is not proved. Runtime correspondence: colours come from the runtime’s shape classes, and the drawn grid comes from the exact specification through an unproved floating-point step.',
    leanLinks: [
      { label: 'Triangular point group D6', path: 'Tessella/Proofs/Tilings/Periodic/PointGroup.lean', theorem: 'triangular_point_group_action' },
    ],
  },
};
