import { render, screen } from '@testing-library/react';
import { Router } from 'wouter';
import { memoryLocation } from 'wouter/memory-location';
import { describe, expect, it } from 'vitest';
import { BOOKS } from '@/catalog/lookup';
import InstrumentPage, { hasInstrumentPage } from '../instrument-page';

describe('book instruments', () => {
  it('has a page component for every instrument a book declares', () => {
    const declared = BOOKS.flatMap(({ slug, book }) => Object.keys(book.instruments ?? {}).map((key) => `${slug}/${key}`));
    expect(declared.length).toBeGreaterThan(0);
    for (const entry of declared) expect(hasInstrumentPage(entry.split('/')[1]), entry).toBe(true);
  });

  it('shows not-found for an instrument the book does not declare', () => {
    render(
      <Router hook={memoryLocation({ path: '/' }).hook}>
        <InstrumentPage bookSlug="e8" instrument="workbench" />
      </Router>,
    );
    expect(screen.queryByRole('navigation', { name: 'Books' })).not.toBeInTheDocument();
  });
});
