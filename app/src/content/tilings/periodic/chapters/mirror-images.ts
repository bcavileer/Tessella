import type { Chapter } from '../../../types';
import { GAL_PASTEUR_2011 } from '@/content/references';

export const mirrorImages: Chapter = {
  title: 'Mirror images',
  idea: 'A chiral tiling has no symmetry that reverses handedness, neither a mirror nor a glide, so it comes in left- and right-handed forms.',
  body: [
    'The snub hexagonal tiling has one hexagon at each vertex, surrounded by four triangles: vertex code 3.3.3.3.6. Around each hexagon the triangles form a pinwheel that leans in one direction. A mirror would make the pinwheel lean the other way, so no reflection or glide reflection maps the tiling onto itself.',
    'The tiling therefore comes in two forms, each the mirror image of the other, and no rotation or slide can turn one into the other. Use the chirality control in the figure: switching from right to left flips the lean of every pinwheel while keeping the same tiles and the same 3.3.3.3.6 corners.',
    'The snub square tiling, 3.3.4.3.4, looks just as twisted but is not chiral: it has mirrors as well as a glide reflection. A glide slides half a step and reflects, reversing handedness; either motion carries the left form onto the right, so the two are the same tiling.',
  ],
  figure: {
    caption: 'Switch the snub hexagonal tiling between its right- and left-handed forms. Each pinwheel of triangles flips its lean.',
    tiling: 'snub-hexagonal',
    patternParams: { snubChirality: 'right' },
    colorScheme: 'sunset',
    zoomLevel: 1.25,
    controls: ['snubChirality'],
  },
  fieldNote:
    'In 1848 Louis Pasteur sorted crystals of a tartrate salt by hand into left- and right-handed forms, the first separation of mirror-image molecules.',
  sources: [GAL_PASTEUR_2011],
  proofBoundary: {
    proved:
      'Exact model: Lean proves that every symmetry of the snub hexagonal specification has a rotation as its linear part, so the tiling has no symmetry that reverses orientation; it also proves that the snub square glide is a tiling symmetry with no fixed point whose square is a lattice translation.',
    open:
      'The mirror-image form is drawn by the runtime, and Lean does not prove a separate chirality result for it. Runtime correspondence: the drawn tiles come from the exact specification through an unproved floating-point transform.',
    leanLinks: [
      { label: 'Snub hexagonal tiling is chiral', path: 'Tessella/Proofs/Tilings/Periodic/Chirality.lean', theorem: 'snubHexagonal_chiral' },
      { label: 'Snub square glide', path: 'Tessella/Proofs/Tilings/Periodic/PointGroup.lean', theorem: 'snubSquareGlide_isTilingSymmetry' },
      { label: 'The glide has no fixed point', path: 'Tessella/Proofs/Tilings/Periodic/PointGroup.lean', theorem: 'snubSquareGlide_no_fixed_point' },
      { label: 'Snub square point group includes reflections', path: 'Tessella/Proofs/Tilings/Periodic/PointGroup.lean', theorem: 'snubSquare_point_group_action' },
    ],
  },
};
