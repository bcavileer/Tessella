import { INITIAL_STATE, writePermalink } from '@/lib/permalink';
import type { TilingState } from '@/types/tiling';
import type { Book, BookChapter, BookFigure, BookPart } from './types';
import { BOOK_PATHS } from './books';

export const book1: Book = {
  title: 'Book I: The Euclidean Plane',
  description: 'How do simple local rules produce patterns that cover the plane?',
  parts: [
    {
      number: 1,
      title: 'Symmetry',
      chapters: [
        { id: '1.1', title: 'Moves that change nothing' },
        { id: '1.2', title: 'Clock turns' },
        { id: '1.3', title: 'Border patterns' },
        { id: '1.4', title: 'The 17 wallpaper groups' },
        { id: '1.5', title: 'Mirror images' },
        { id: '1.6', title: 'Why only 2, 3, 4 and 6' },
        { id: '1.7', title: 'Symmetry in colour' },
      ],
    },
    {
      number: 2,
      title: 'Building tilings',
      chapters: [
        {
          id: '2.1',
          title: 'The 360° rule',
          idea: 'In a tiling of the plane, the angles around a vertex must add up to 360°.',
          fieldNote: 'Johannes Kepler described tilings of regular polygons in Harmonices Mundi in 1619.',
          figure: {
            caption: 'Pick a vertex and add up the angles of the tiles that meet there.',
            tiling: 'truncated-trihexagonal',
            controls: ['tiling', 'truncationLevel'],
          },
        },
        { id: '2.2', title: 'Reading vertex codes' },
        { id: '2.3', title: 'Sorting the eleven' },
        { id: '2.4', title: 'Dual tilings' },
        { id: '2.5', title: 'Mixing corner types' },
        { id: '2.6', title: 'Shapes that tile on their own' },
        { id: '2.7', title: 'Curved surfaces' },
        { id: '2.8', title: 'Tiles you can hold' },
      ],
    },
    {
      number: 3,
      title: 'Order without repetition',
      chapters: [
        { id: '3.1', title: "Pentagons don't fit" },
        {
          id: '3.2',
          title: 'Growing by subdivision',
          idea: 'A substitution rule splits a shape into smaller shapes. Repeating the rule produces the structure of a Penrose tiling at finer scales.',
          fieldNote: 'Martin Gardner introduced Penrose tilings to Scientific American readers in 1977.',
          figure: {
            caption: 'Raise the detail level, then compare the rhombi with the kites and darts.',
            tiling: 'penrose',
            patternParams: { penroseType: 'P3', iterations: 4 },
            controls: ['penroseType', 'iterations'],
          },
        },
        { id: '3.3', title: 'Kites, darts, rhombi and matching rules' },
        { id: '3.4', title: 'Slicing a higher-dimensional grid' },
        {
          id: '3.5',
          title: 'Phasons',
          idea: 'The Ammann–Beenker construction selects points from a four-dimensional grid. Shifting the selection window changes which points are accepted and can rearrange nearby tiles.',
          fieldNote: 'Physicists use phason flips to describe local rearrangements in quasicrystals.',
          figure: {
            caption: 'Move one slider by a small step and look for where the squares and rhombi change.',
            tiling: 'ammann-beenker',
            patternParams: { ammannConstruction: 'cut-and-project', phasonX: 0, phasonY: 0 },
            controls: ['phasonX', 'phasonY'],
          },
        },
        { id: '3.6', title: 'The silver ratio' },
        { id: '3.7', title: 'Hearing a pattern' },
        { id: '3.8', title: 'Quasicrystals' },
        { id: '3.9', title: 'One tile is enough' },
        { id: '3.10', title: 'Tiles that compute' },
      ],
    },
    {
      number: 4,
      title: 'Tilings that move',
      chapters: [
        { id: '4.0', title: 'Who are my neighbours?' },
        { id: '4.1', title: 'Game of Life' },
        { id: '4.2', title: 'Rules for uneven neighbourhoods' },
        { id: '4.3', title: "Langton's Ant" },
        { id: '4.4', title: 'Waves and reaction-diffusion' },
        { id: '4.5', title: 'Three colours for Penrose' },
        { id: '4.6', title: 'Morphing into the dual' },
        { id: '4.7', title: 'Hinged tilings' },
        { id: '4.8', title: 'The endless zoom' },
        { id: '4.9', title: 'Turning and colour waves' },
        { id: '4.10', title: 'Random tilings' },
      ],
    },
    {
      number: 5,
      title: 'Proof and mystery',
      chapters: [
        { id: '5.1', title: 'What a proof checker does' },
        { id: '5.2', title: 'What Tessella has proved' },
        { id: '5.3', title: 'Exact numbers' },
        { id: '5.4', title: 'Machine proofs in history' },
        { id: '5.5', title: 'Still unsolved' },
      ],
    },
  ],
};

export function getPart(number: number): BookPart | undefined {
  return book1.parts.find((part) => part.number === number);
}

export function getChapter(id: string): BookChapter | undefined {
  return book1.parts.flatMap((part) => part.chapters).find((chapter) => chapter.id === id);
}

export function figureToTilingState(figure: BookFigure): TilingState {
  const state = structuredClone(INITIAL_STATE);
  state.currentTiling = figure.tiling;
  state.patternParams = { ...state.patternParams, ...figure.patternParams };
  return state;
}

export function lensHref(
  path: typeof BOOK_PATHS.book1.explore | typeof BOOK_PATHS.book1.proof,
  state: TilingState,
  figureId?: string,
): string {
  return stateHref(path, state, figureId);
}

export function chaptersHref(state: TilingState, figureId?: string): string {
  return stateHref(BOOK_PATHS.book1.home, state, figureId);
}

export function partHref(partNumber: number): string {
  return `${BOOK_PATHS.book1.part}/${partNumber}`;
}

export function chapterHref(
  chapterId: string,
  state?: TilingState,
  figureId?: string,
): string {
  const path = `${BOOK_PATHS.book1.chapter}/${encodeURIComponent(chapterId)}`;
  if (!state) return path;
  return stateHref(path, state, figureId);
}

function stateHref(path: string, state: TilingState, figureId?: string): string {
  const url = new URL(path, 'https://tessella.invalid');
  if (figureId !== undefined) url.searchParams.set('figure', figureId);
  return path + writePermalink(url, state).search;
}
