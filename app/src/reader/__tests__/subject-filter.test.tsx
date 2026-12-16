import { render, screen, within } from '@testing-library/react';
import userEvent from '@testing-library/user-event';
import { useState } from 'react';
import { describe, expect, it } from 'vitest';
import type { MscSelection } from '@/content/msc';
import { SubjectFilter } from '../subject-filter';

function Harness({ initial = null }: { initial?: MscSelection | null }) {
  const [selection, setSelection] = useState<MscSelection | null>(initial);
  return (
    <>
      <SubjectFilter selection={selection} onSelect={setSelection} />
      <span aria-label="selection">{selection ?? 'none'}</span>
    </>
  );
}

const value = () => screen.getByLabelText('selection').textContent;

describe('SubjectFilter', () => {
  it('lists subjects grouped by area and selects a code, then clears it', async () => {
    const user = userEvent.setup();
    render(<Harness />);
    expect(value()).toBe('none');

    await user.click(screen.getByText('Subjects'));
    const area = screen.getByRole('group', { name: 'Convex and discrete geometry' });
    await user.click(within(area).getByRole('button', { name: /^52C23/ }));
    expect(value()).toBe('52C23');

    expect(screen.getByText(/Quasicrystals and aperiodic tilings/)).toBeInTheDocument();
    await user.click(screen.getByRole('button', { name: 'Clear subject filter 52C23' }));
    expect(value()).toBe('none');
    expect(screen.queryByRole('button', { name: /Clear subject filter/ })).not.toBeInTheDocument();
  });

  it('selects a whole area and toggles it off by selecting it again', async () => {
    const user = userEvent.setup();
    render(<Harness />);
    await user.click(screen.getByText('Subjects'));
    const area = screen.getByRole('group', { name: 'Convex and discrete geometry' });
    await user.click(within(area).getByRole('button', { name: /^52-XX/ }));
    expect(value()).toBe('52-XX');

    await user.click(screen.getByText('Subjects'));
    await user.click(within(screen.getByRole('group', { name: 'Convex and discrete geometry' }))
      .getByRole('button', { name: /^52-XX/ }));
    expect(value()).toBe('none');
  });

  it('narrows the list as you search and explains an empty result', async () => {
    const user = userEvent.setup();
    render(<Harness />);
    await user.click(screen.getByText('Subjects'));

    const search = screen.getByRole('searchbox', { name: 'Search subjects' });
    await user.type(search, 'root systems');
    expect(screen.getByRole('button', { name: /^17B22/ })).toBeInTheDocument();
    expect(screen.queryByRole('button', { name: /^52C23/ })).not.toBeInTheDocument();

    await user.clear(search);
    await user.type(search, 'zzzz');
    expect(screen.getByRole('status')).toHaveTextContent('No subjects match “zzzz”.');
  });

  it('moves between related subjects and closes on Escape', async () => {
    const user = userEvent.setup();
    render(<Harness initial="52C20" />);
    await user.click(screen.getByRole('button', { name: '52C23' }));
    expect(value()).toBe('52C23');

    const details = screen.getByText('Subjects').closest('details')!;
    await user.click(screen.getByText('Subjects'));
    expect(details.open).toBe(true);
    await user.keyboard('{Escape}');
    expect(details.open).toBe(false);
  });
});
