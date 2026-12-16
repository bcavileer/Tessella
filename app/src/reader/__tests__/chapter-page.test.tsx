import { render, screen } from '@testing-library/react';
import { Router } from 'wouter';
import { memoryLocation } from 'wouter/memory-location';
import { describe, expect, it } from 'vitest';
import { getChapter } from '@/catalog/lookup';
import ChapterPage from '../chapter-page';

describe('ChapterPage sources', () => {
  it('renders cited sources as external links', () => {
    const sources = getChapter('periodic', 'machine-proofs-in-history')?.chapter.sources ?? [];
    render(
      <Router hook={memoryLocation({ path: '/books/periodic/chapters/machine-proofs-in-history' }).hook}>
        <ChapterPage bookSlug="periodic" chapterName="machine-proofs-in-history" />
      </Router>,
    );

    expect(screen.getByRole('region', { name: 'Sources' })).toBeInTheDocument();
    for (const source of sources) {
      expect(screen.getByRole('link', { name: source.citation })).toHaveAttribute('href', source.url);
      expect(screen.getByRole('link', { name: source.citation })).toHaveAttribute('target', '_blank');
      expect(screen.getByRole('link', { name: source.citation })).toHaveAttribute('rel', 'noopener noreferrer');
    }
  });
});
