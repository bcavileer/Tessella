import type { PatternParameters, TilingType } from '@/types/tiling';

export type InlineControlKey = 'tiling' | keyof PatternParameters;

export interface BookFigure {
  caption: string;
  tiling: TilingType;
  patternParams?: PatternParameters;
  controls: readonly InlineControlKey[];
}

export interface BookChapter {
  id: string;
  title: string;
  idea?: string;
  figure?: BookFigure;
  fieldNote?: string;
}

export interface BookPart {
  number: number;
  title: string;
  chapters: readonly BookChapter[];
}

export interface Book {
  title: string;
  description: string;
  parts: readonly BookPart[];
}
