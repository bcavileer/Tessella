import type { Chapter } from '../../../types';
import {
  BASIC_DZUKLEVSKI_SLIVKOVA_2023,
  BASIC_HEESCH_2021,
  BERGER_1966,
  SMITH_HAT_2023,
  SMITH_SPECTRE_2023,
} from '@/content/references';

export const stillUnsolved: Chapter = {
  title: 'Still unsolved',
  idea: 'Some questions about tiling remain open, even though related problems have been settled.',
  body: [
    'Given one ordinary polygon, is there an algorithm that always decides whether copies tile the plane? For finite sets of edge-matched Wang squares, Berger proved the tiling problem undecidable; those unit squares carry colours on their edges and can only be translated. That result does not settle the single-polygon question, which remains open. A different one-tile question has been settled. Every tiling by copies of the 2023 hat is non-periodic, although those tilings need reflected copies of the hat; its relative, the Spectre, forces non-periodic tilings using unreflected copies alone.',
    'Heesch’s problem asks how many rings of copies can surround a shape that does not tile the plane. A shape that tiles can be surrounded forever; known examples of non-tiling shapes reach six complete rings. Whether every finite number is possible, or there is a largest, is open.',
  ],
  fieldNote:
    'The hat was found by David Smith, a retired print technician, and its aperiodicity proved with Joseph Samuel Myers, Craig Kaplan and Chaim Goodman-Strauss.',
  proofBoundary: {
    proved:
      'Exact model: no Lean theorem is linked here. The cited undecidability result concerns finite sets of edge-matched Wang squares; it does not settle the single-polygon question.',
    open:
      'Whether copies of one polygon tile the plane can be decided, and whether finite Heesch numbers are bounded, remain open mathematical questions. Runtime correspondence: not applicable.',
  },
  sources: [
    BERGER_1966,
    SMITH_HAT_2023,
    SMITH_SPECTRE_2023,
    BASIC_HEESCH_2021,
    BASIC_DZUKLEVSKI_SLIVKOVA_2023,
  ],
};
