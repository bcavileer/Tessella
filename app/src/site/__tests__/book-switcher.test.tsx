import { render, screen } from '@testing-library/react';
import userEvent from '@testing-library/user-event';
import { Router } from 'wouter';
import { memoryLocation } from 'wouter/memory-location';
import { describe, expect, it } from 'vitest';
import { BookSwitcher } from '../book-switcher';

function setup(book?: string) {
  const { hook, history } = memoryLocation({ path: '/', record: true });
  render(
    <Router hook={hook}>
      <BookSwitcher book={book} />
    </Router>,
  );
  return { history, user: userEvent.setup() };
}

const open = (user: ReturnType<typeof userEvent.setup>) => user.click(screen.getByText(/Books|Geometry I/, { selector: 'summary span' }));

describe('BookSwitcher', () => {
  it('shows the current book and expands only its series', async () => {
    const { user } = setup('aperiodic');
    expect(screen.getByText('Geometry II · Aperiodic Order', { selector: 'summary span' })).toBeInTheDocument();
    await user.click(screen.getByText('Geometry II · Aperiodic Order', { selector: 'summary span' }));

    expect(screen.getByRole('button', { name: /^Geometry$/ })).toHaveAttribute('aria-expanded', 'true');
    expect(screen.getByRole('button', { name: /Foundations, Logic & Verification/ })).toHaveAttribute('aria-expanded', 'false');
    expect(screen.getByRole('link', { name: /E8/ })).toBeInTheDocument();

    await user.click(screen.getByRole('button', { name: /Foundations, Logic & Verification/ }));
    expect(screen.getByRole('link', { name: /Proof & Verification/ })).toBeInTheDocument();
  });

  it('filters across collapsed series and opens the first match on Enter', async () => {
    const { user, history } = setup();
    await open(user);
    await user.type(screen.getByRole('searchbox', { name: 'Search books' }), 'e8{Enter}');
    expect(history.at(-1)).toBe('/books/e8');
  });

  it('says so when nothing matches', async () => {
    const { user } = setup();
    await open(user);
    await user.type(screen.getByRole('searchbox', { name: 'Search books' }), 'zzzz');
    expect(screen.getByText('No matching books')).toBeInTheDocument();
  });

  it('moves between results with the arrow keys', async () => {
    const { user } = setup('periodic');
    await user.click(screen.getByText(/Geometry I · /, { selector: 'summary span' }));
    await user.click(screen.getByRole('searchbox', { name: 'Search books' }));
    await user.keyboard('{ArrowDown}');
    expect(screen.getByRole('button', { name: /^Number Theory$/ })).toHaveFocus();
    await user.keyboard('{ArrowDown}');
    expect(screen.getByRole('button', { name: /^Geometry$/ })).toHaveFocus();
    await user.keyboard('{ArrowDown}');
    expect(screen.getByRole('link', { name: /Periodic Tilings/ })).toHaveFocus();
    await user.keyboard('{ArrowUp}{ArrowUp}{ArrowUp}');
    expect(screen.getByRole('searchbox', { name: 'Search books' })).toHaveFocus();
  });
});
