import { fireEvent, render, screen } from '@testing-library/react';
import { describe, expect, it } from 'vitest';
import { Parity } from '../instrument';

describe('Parity', () => {
  it('follows the argument for the chosen pair and resets', () => {
    render(<Parity caption="Can p² equal 2q²?" />);
    const status = screen.getByRole('status');
    expect(status).toHaveTextContent('p² ≠ 2q²');
    expect(status).toHaveTextContent('49 is odd and 50 is even.');

    fireEvent.change(screen.getByRole('slider', { name: 'p' }), { target: { value: '4' } });
    fireEvent.change(screen.getByRole('slider', { name: 'q' }), { target: { value: '2' } });
    expect(status).toHaveTextContent('Not in lowest terms');
    expect(status).toHaveTextContent('4/2 reduces to 2/1');
    expect(screen.getByRole('list', { name: 'Parity argument for this pair' })).toHaveTextContent('q = 2 is even too');

    fireEvent.click(screen.getByRole('button', { name: 'Reset' }));
    expect(status).toHaveTextContent('49 is odd and 50 is even.');
  });
});
