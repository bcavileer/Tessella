import type { Book } from '../../types';
import { tilingWorkbench } from '../instruments';
import { movesThatChangeNothing } from './chapters/moves-that-change-nothing';
import { clockTurns } from './chapters/clock-turns';
import { borderPatterns } from './chapters/border-patterns';
import { the17WallpaperGroups } from './chapters/the-17-wallpaper-groups';
import { mirrorImages } from './chapters/mirror-images';
import { whyOnly234And6 } from './chapters/why-only-2-3-4-and-6';
import { symmetryInColour } from './chapters/symmetry-in-colour';
import { the360Rule } from './chapters/the-360-rule';
import { readingVertexCodes } from './chapters/reading-vertex-codes';
import { sortingTheEleven } from './chapters/sorting-the-eleven';
import { dualTilings } from './chapters/dual-tilings';
import { mixingCornerTypes } from './chapters/mixing-corner-types';
import { shapesThatTileOnTheirOwn } from './chapters/shapes-that-tile-on-their-own';
import { curvedSurfaces } from './chapters/curved-surfaces';
import { tilesYouCanHold } from './chapters/tiles-you-can-hold';
import { whatAProofCheckerDoes } from './chapters/what-a-proof-checker-does';
import { whatTessellaHasProved } from './chapters/what-tessella-has-proved';
import { machineProofsInHistory } from './chapters/machine-proofs-in-history';

export const periodic: Book = {
  title: 'Periodic Tilings & Symmetry',
  description: 'Lattices, regular and semiregular tilings, vertex configurations, chirality, and the wallpaper groups.',
  msc: { primary: '52C20', secondary: ['20H15', '68V20', '03B35'] },
  leanRoots: ['Tessella/Exact/Tilings/Periodic/*', 'Tessella/Proofs/Tilings/Periodic/*'],
  instruments: { workbench: tilingWorkbench },
  parts: {
    'symmetry': {
      title: 'Symmetry',
      intro: 'A symmetry is a turn, mirror flip or slide that carries a pattern exactly onto itself. This part counts those moves in strips and in the plane, and explains why a tiling that repeats in two independent directions allows nontrivial turns of order 2, 3, 4 or 6.',
      chapters: {
        'moves-that-change-nothing': movesThatChangeNothing,
        'clock-turns': clockTurns,
        'border-patterns': borderPatterns,
        'the-17-wallpaper-groups': the17WallpaperGroups,
        'mirror-images': mirrorImages,
        'why-only-2-3-4-and-6': whyOnly234And6,
        'symmetry-in-colour': symmetryInColour,
      },
    },
    'building-tilings': {
      title: 'Building tilings',
      intro: 'Every corner of a tiling must close up to exactly 360°. Starting from that one rule, this part finds the eleven uniform tilings made of regular polygons, mixes corner types, asks which single shapes tile on their own, and bends the rule onto curved surfaces.',
      chapters: {
        'the-360-rule': the360Rule,
        'reading-vertex-codes': readingVertexCodes,
        'sorting-the-eleven': sortingTheEleven,
        'dual-tilings': dualTilings,
        'mixing-corner-types': mixingCornerTypes,
        'shapes-that-tile-on-their-own': shapesThatTileOnTheirOwn,
        'curved-surfaces': curvedSurfaces,
        'tiles-you-can-hold': tilesYouCanHold,
      },
    },
    'proof-and-verification': {
      title: 'Proof and verification',
      intro: 'How do we know a tiling claim is true? This part explains what a proof checker guarantees, separates what is proved from what is only drawn, and looks at machine-checked proofs in the history of geometry.',
      chapters: {
        'what-a-proof-checker-does': whatAProofCheckerDoes,
        'what-tessella-has-proved': whatTessellaHasProved,
        'machine-proofs-in-history': machineProofsInHistory,
      },
    },
  },
};
