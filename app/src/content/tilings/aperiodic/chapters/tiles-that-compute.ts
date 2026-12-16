import type { Chapter } from '../../../types';

export const tilesThatCompute: Chapter = {
  title: 'Tiles that compute',
  idea: 'Square tiles with coloured edges can simulate any computer, so whether they tile the plane cannot be decided in general.',
  body: [
    'A Wang tile is a unit square with a colour on each edge. Copies may only be translated, not rotated or reflected, and touching edges must have matching colours. Hao Wang conjectured in 1961 that every set that tiles the plane also has a periodic tiling. Under that conjecture, two searches run in parallel: one looks for a repeating cell; the other looks for a finite square that cannot be tiled. Compactness makes the second search find such a square whenever no plane tiling exists, so one search would always finish.',
    'Robert Berger disproved the conjecture in 1966. From any Turing machine he built a finite set of Wang tiles that tiles the plane exactly when the machine never halts, so no algorithm can decide tiling in general. The proof needed, and Berger exhibited, an aperiodic set: 20,426 tiles that tile the plane but never periodically.',
    'The sets then shrank: Raphael Robinson reached 56 tiles in 1971, Jarkko Kari 14 and Karel Culik 13. In 2015 Emmanuel Jeandel and Michaël Rao found a set of 11 tiles with 4 colours and proved that no aperiodic Wang set is smaller. Tessella draws no Wang tiles yet, so there is no figure here.',
  ],
  fieldNote:
    'In 2010 Nick Owens and Susan Stepney ran Conway’s Game of Life on Penrose rhombus tilings, a different way that tiles can carry computation.',
  proofBoundary: {
    proved:
      'Exact model: nothing here is formalised; Wang tiles, Turing machines and undecidability are outside the Lean model.',
    open:
      'Every result here is cited from the literature. Runtime correspondence: not applicable, since Tessella does not generate Wang tilings.',
  },
};
