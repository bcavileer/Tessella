import { render, screen } from '@testing-library/react';
import { Router } from 'wouter';
import { memoryLocation } from 'wouter/memory-location';
import { describe, expect, it } from 'vitest';
import { getChapter } from '@/catalog/lookup';
import ChapterPage from '../chapter-page';

describe('ChapterPage sources', () => {
  it('renders cited sources as external links', () => {
    const bookSlug = 'proof-and-verification';
    const chapterName = 'machine-proofs-in-history';
    const sources = getChapter(bookSlug, chapterName)?.chapter.sources ?? [];
    render(
      <Router hook={memoryLocation({ path: `/books/${bookSlug}/chapters/${chapterName}` }).hook}>
        <ChapterPage bookSlug={bookSlug} chapterName={chapterName} />
      </Router>,
    );

    expect(screen.getByRole('region', { name: 'Sources' })).toBeInTheDocument();
    sources.forEach((source, index) => {
      const link = screen.getByRole('link', { name: `[${index + 1}] ${source.citation}` });
      expect(link).toHaveAttribute('href', source.url);
      expect(link).toHaveAttribute('target', '_blank');
      expect(link).toHaveAttribute('rel', 'noopener noreferrer');
    });
  });
});
