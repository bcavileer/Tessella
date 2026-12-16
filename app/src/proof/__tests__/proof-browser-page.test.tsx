import { render, screen, within } from '@testing-library/react';
import userEvent from '@testing-library/user-event';
import { Router } from 'wouter';
import { memoryLocation } from 'wouter/memory-location';
import { describe, expect, it } from 'vitest';
import { SHARED_PATHS } from '@/catalog/routes';
import ProofBrowserPage from '../proof-browser-page';
import {
  LEAN_SOURCE_MODULES,
  groupLeanModules,
  leanModuleShortName,
  leanSourceHref,
} from '../lean-source';

function renderPage() {
  render(
    <Router hook={memoryLocation({ path: '/proofs' }).hook}>
      <ProofBrowserPage />
    </Router>,
  );
  return { user: userEvent.setup() };
}

describe('ProofBrowserPage', () => {
  it('lists every published Lean module grouped by namespace and linked to its source', () => {
    renderPage();
    expect(screen.getByRole('heading', { name: 'Proofs', level: 1 })).toBeInTheDocument();
    expect(screen.queryByText(/For each chapter/)).not.toBeInTheDocument();

    for (const { namespace, modules } of groupLeanModules(LEAN_SOURCE_MODULES)) {
      const section = screen.getByRole('region', { name: namespace });
      for (const module of modules) {
        const link = within(section).getByRole('link', {
          name: `${leanModuleShortName(module.name)} ${module.path}`,
        });
        expect(link).toHaveAttribute(
          'href',
          leanSourceHref(module.path, undefined, SHARED_PATHS.proof),
        );
      }
    }
  });

  it('filters modules by name or path and shows an empty state when none match', async () => {
    const { user } = renderPage();
    const input = screen.getByRole('searchbox', { name: 'Filter modules' });

    await user.type(input, 'Chirality');
    expect(screen.getByText('1 module')).toBeInTheDocument();
    expect(screen.getByRole('link', { name: /Chirality/ })).toBeInTheDocument();

    await user.clear(input);
    await user.type(input, 'no-such-module');
    expect(screen.getByText('0 modules')).toBeInTheDocument();
    expect(screen.getByText('No matching modules.')).toBeInTheDocument();
  });
});
