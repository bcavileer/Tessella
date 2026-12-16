import type { ColorScheme, PatternParameters, TilingType } from '@/types/tiling';

export type ViewControlKey = 'tiling' | 'rotation' | 'colorScheme';
export type InlineControlKey = ViewControlKey | keyof PatternParameters;

export interface BookFigure {
  caption: string;
  tiling: TilingType;
  patternParams?: PatternParameters;
  rotation?: number;
  colorScheme?: Exclude<ColorScheme, 'custom'>;
  zoomLevel?: number;
  controls: readonly InlineControlKey[];
}

export interface LeanLink {
  label: string;
  path: string;
  theorem?: string;
}

export interface ProofBoundary {
  proved: string;
  open: string;
  leanLinks?: readonly LeanLink[];
}

export interface BookChapter {
  id: string;
  title: string;
  idea?: string;
  body?: readonly string[];
  figure?: BookFigure;
  instrument?: { kind: 'square-grid-symmetry'; caption: string };
  fieldNote?: string;
  proofBoundary?: ProofBoundary;
  upcomingNote?: string;
}

export interface BookPart {
  number: number;
  title: string;
  intro: string;
  chapters: readonly BookChapter[];
}

export interface Book {
  title: string;
  description: string;
  parts: readonly BookPart[];
}
