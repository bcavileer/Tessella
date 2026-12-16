import type { ComponentType, LazyExoticComponent } from 'react';
import type { PatternParameters, TilingType } from '@/tilings/generate/types';
import type { ColorScheme } from '@/tilings/scene/state';
import type { MscCode } from './msc';

// Series -> Book -> Part -> Chapter. A name is written once, as the key under
// its parent; numbers ("Book I", "1.1") are computed from position.

export type ViewControlKey = 'tiling' | 'rotation' | 'colorScheme';
export type InlineControlKey = ViewControlKey | keyof PatternParameters;

export interface Figure {
  caption: string;
  tiling: TilingType;
  patternParams?: PatternParameters;
  rotation?: number;
  colorScheme?: Exclude<ColorScheme, 'custom'>;
  zoomLevel?: number;
  controls: readonly InlineControlKey[];
}

export interface Instrument {
  caption: string;
  Component: ComponentType<{ caption: string }> | LazyExoticComponent<ComponentType<{ caption: string }>>;
}

export interface ChapterSource {
  id: string;
  citation: string;
  url: string;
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

export interface Chapter {
  title: string;
  idea?: string;
  body?: readonly string[];
  figure?: Figure;
  instrument?: Instrument;
  fieldNote?: string;
  sources?: readonly ChapterSource[];
  proofBoundary?: ProofBoundary;
  upcomingNote?: string;
}

export interface Part {
  title: string;
  intro: string;
  chapters: Record<string, Chapter>;
}

export interface MscClassification {
  primary: MscCode;
  secondary?: readonly MscCode[];
}

export interface BookInstrument {
  title: string;
  description: string;
}

export interface Book {
  title: string;
  description: string;
  msc: MscClassification;
  leanRoots: readonly string[];
  parts: Record<string, Part>;
  /** Interactive pages, keyed by the name that selects their component. */
  instruments?: Record<string, BookInstrument>;
}

export interface Series {
  title: string;
  description: string;
  books: Record<string, Book>;
}
