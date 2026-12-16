import type { Chapter } from '../../../types';

export const stillUnsolved: Chapter = {
  title: 'Still unsolved',
  idea: 'Simple-sounding questions about tiles remain open, and some of Tessella’s own claims still await proof.',
  body: [
    'Given one ordinary polygon, is there an algorithm that always decides whether copies tile the plane? For finite sets of edge-matched Wang squares, Berger proved the tiling problem undecidable; those unit squares carry colours on their edges and can only be translated. That result does not settle the single-polygon question, which remains open. A different one-tile question has been settled. Every tiling by copies of the 2023 hat is non-periodic, although those tilings need reflected copies of the hat; its relative, the Spectre, forces non-periodic tilings using unreflected copies alone.',
    'Heesch’s problem asks how many rings of copies can surround a shape that does not tile the plane. A shape that tiles can be surrounded forever; the record for a shape that cannot stands at six complete rings, reported by Bojan Bašić in a paper published in 2021. Whether every finite number is possible, or there is a largest, is open.',
    'Tessella has its own list. The matching rules and aperiodicity of Penrose tilings, the classification of the seventeen wallpaper groups, the crystallographic restriction, and a proof that any visible frame is completely covered all remain unformalised. Each is a definite, checkable target rather than a matter of opinion.',
  ],
  fieldNote:
    'The hat was found by David Smith, a retired print technician, and its aperiodicity proved with Joseph Samuel Myers, Craig Kaplan and Chaim Goodman-Strauss.',
  proofBoundary: {
    proved:
      'Exact model: nothing in the list above is formalised in Tessella; the open questions about single tiles and Heesch numbers are open for everyone.',
    open:
      'Penrose matching rules and aperiodicity, wallpaper and frieze group classification, and the crystallographic restriction are all unproved in Lean here. Runtime correspondence is missing for periodic tilings beyond input checks.',
  },
};
