import { render, screen } from '@testing-library/react';
import userEvent from '@testing-library/user-event';
import { describe, expect, it } from 'vitest';
import { CommonStep } from '../instrument';

describe('CommonStep', () => {
  it('opens on a step that misses 1 and reaches a miss and a landing on the flag by keyboard', async () => {
    const user = userEvent.setup();
    render(<CommonStep caption="Which steps land on both 1 and the flag?" />);
    const status = screen.getByRole('status');
    expect(status).toHaveTextContent('Step misses 1');
    expect(status).toHaveTextContent('3 steps fall short of 1 and 4 overshoot');

    screen.getByRole('button', { name: /Stretch the row of steps/ }).focus();
    await user.keyboard('{ArrowRight}');
    expect(status).toHaveTextContent('Step misses the flag');
    expect(status).toHaveTextContent('3 steps land on 1, but 2 steps fall short of the flag and 3 overshoot.');

    await user.keyboard('{ArrowLeft}');
    expect(status).toHaveTextContent('Lands on both');
    expect(status).toHaveTextContent('4 steps land on 1 and 3 land on the flag, so the flag is 3/4.');
    expect(screen.getByText('Flag = 3/4')).toBeInTheDocument();

    await user.keyboard('{ArrowLeft}{ArrowLeft}{ArrowLeft}{ArrowLeft}');
    expect(status).toHaveTextContent('so the flag is 6/8, the same point as 3/4.');
  });

  it('leaves an exact fit with a fine nudge and settles back on it', async () => {
    const user = userEvent.setup();
    render(<CommonStep caption="Fine nudge" />);
    const status = screen.getByRole('status');
    screen.getByRole('button', { name: /Stretch the row of steps/ }).focus();
    await user.keyboard('{ArrowLeft}');
    expect(status).toHaveTextContent('Lands on both');

    await user.keyboard('{Shift>}{ArrowRight}{/Shift}');
    expect(status).toHaveTextContent('Step misses 1');
    expect(status).toHaveTextContent('3 steps fall short of 1 and 4 overshoot');

    await user.keyboard('{Enter}');
    expect(status).toHaveTextContent('Lands on both');
  });

  it('moves the flag by keyboard and resets on Escape', async () => {
    const user = userEvent.setup();
    render(<CommonStep caption="Flag" />);
    const status = screen.getByRole('status');
    screen.getByRole('button', { name: /Stretch the row of steps/ }).focus();
    await user.keyboard('{ArrowRight}');

    screen.getByRole('button', { name: /Move the flag/ }).focus();
    await user.keyboard('{ArrowRight}');
    expect(status).toHaveTextContent('3 steps land on 1 and 3 land on the flag, so the flag is 3/3, the same point as 1.');
    await user.keyboard('{Shift>}{ArrowLeft}{/Shift}');
    expect(status).toHaveTextContent('2 steps fall short of the flag and 3 overshoot');

    await user.keyboard('{Escape}');
    expect(status).toHaveTextContent('Step misses 1');
    await user.click(screen.getByRole('button', { name: 'Reset' }));
    expect(status).toHaveTextContent('Step misses 1');
  });
});
