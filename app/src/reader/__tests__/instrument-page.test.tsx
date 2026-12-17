import { render, screen } from '@testing-library/react';
import { Router } from 'wouter';
import { memoryLocation } from 'wouter/memory-location';
import { describe, expect, it } from 'vitest';
import { BOOKS } from '@/catalog/lookup';
import InstrumentPage, { hasInstrumentPage } from '../instrument-page';

describe('standalone instruments', () => {
  it('has a page component for every instrument listed by a book', () => {
    const declared = BOOKS.flatMap(({ slug, book }) =>
      (book.instruments ?? []).map((instrument) => `${slug}/${instrument}`),
    );
    expect(declared.length).toBeGreaterThan(0);
    for (const entry of declared) expect(hasInstrumentPage(entry.split('/')[1]), entry).toBe(true);
  });

  it('uses valid book context from the query string', () => {
    const location = memoryLocation({ path: '/instruments/tiling-workbench?book=periodic' });
    render(
      <Router hook={location.hook}>
        <InstrumentPage instrument="tiling-workbench" />
      </Router>,
    );
    expect(screen.getByRole('navigation', { name: 'Books' })).toHaveTextContent('Geometry I · Periodic Tilings & Symmetry');
  });

  it('shows not-found for an unknown instrument', () => {
    const location = memoryLocation({ path: '/instruments/unknown' });
    render(
      <Router hook={location.hook}>
        <InstrumentPage instrument="unknown" />
      </Router>,
    );
    expect(screen.queryByRole('navigation', { name: 'Books' })).not.toBeInTheDocument();
  });
});
