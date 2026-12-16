import { render, screen, within } from '@testing-library/react';
import userEvent from '@testing-library/user-event';
import { Router } from 'wouter';
import { memoryLocation } from 'wouter/memory-location';
import { describe, expect, it } from 'vitest';
import { SHARED_PATHS } from '@/catalog/routes';
import ProofBrowserPage from '../proof-browser-page';
import { leanSourceHref } from '../lean-source';
import {
  HEADLINE_THEOREMS,
  groupHeadlineTheorems,
} from '../proof-ledger';

function renderPage() {
  render(
    <Router hook={memoryLocation({ path: '/proofs' }).hook}>
      <ProofBrowserPage />
    </Router>,
  );
  return { user: userEvent.setup() };
}

describe('ProofBrowserPage', () => {
  it('lists the headline theorem ledger independently of chapter citations', () => {
    renderPage();
    expect(screen.getByRole('heading', { name: 'Proofs', level: 1 })).toBeInTheDocument();
    expect(screen.getByText(`${HEADLINE_THEOREMS.length} theorems`)).toBeInTheDocument();
    expect(screen.queryByText(/For each chapter/)).not.toBeInTheDocument();

    const theorem = HEADLINE_THEOREMS.find(({ name }) => name === 'square_polygons_tile_plane')!;
    const group = groupHeadlineTheorems([theorem])[0];
    const section = screen.getByRole('region', { name: `${group.namespace}: ${group.module}` });
    const theoremLink = within(section).getByRole('link', { name: theorem.name });
    expect(theoremLink.closest('li')).toHaveTextContent('Exact model');
  });

  it('filters by theorem, module, or assurance tier and links to the cited declaration', async () => {
    const { user } = renderPage();
    const input = screen.getByRole('searchbox', { name: 'Filter theorems' });

    await user.type(input, 'closed_slider_tilePolygons_tile_plane');
    expect(screen.getAllByText('1 theorem')).toHaveLength(2);
    const theorem = HEADLINE_THEOREMS.find(({ name }) => name === 'closed_slider_tilePolygons_tile_plane')!;
    expect(screen.getByRole('link', { name: theorem.name })).toHaveAttribute(
      'href',
      leanSourceHref(theorem.path, theorem.name, SHARED_PATHS.proof),
    );

    await user.clear(input);
    await user.type(input, 'runtimeCorrespondence');
    expect(screen.getAllByText('Runtime correspondence').length).toBeGreaterThan(0);
    expect(screen.queryByText('Exact model')).not.toBeInTheDocument();

    await user.clear(input);
    await user.type(input, 'no-such-theorem');
    expect(screen.getByText('0 theorems')).toBeInTheDocument();
    expect(screen.getByText('No matching theorems.')).toBeInTheDocument();
  });
});
