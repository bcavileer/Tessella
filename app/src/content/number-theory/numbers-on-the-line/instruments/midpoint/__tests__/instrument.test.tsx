import { render, screen } from '@testing-library/react';
import userEvent from '@testing-library/user-event';
import { describe, expect, it } from 'vitest';
import { Midpoint } from '../instrument';

describe('Midpoint', () => {
  it('moves an endpoint by keyboard and resets with Escape', async () => {
    const user = userEvent.setup();
    render(<Midpoint caption="Is there a fraction between these two?" />);
    const status = screen.getByRole('status');
    expect(status).toHaveTextContent('Midpoint 5/12');
    expect(status).toHaveTextContent('so 1/2 is not the next fraction after 1/3');
    expect(status).toHaveTextContent('Its denominator, 12, is larger than 8');

    screen.getByRole('button', { name: /Move endpoint a/ }).focus();
    await user.keyboard('{ArrowRight}');
    expect(status).toHaveTextContent('Midpoint 7/16');

    await user.keyboard('{Escape}');
    expect(status).toHaveTextContent('Midpoint 5/12');
  });
});
