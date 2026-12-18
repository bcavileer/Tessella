import { fireEvent, render, screen } from '@testing-library/react';
import { describe, expect, it } from 'vitest';
import { DiagonalRearrangement } from '../instrument';

describe('DiagonalRearrangement', () => {
  it('reads area 2 at both ends and settles a released slider', () => {
    render(<DiagonalRearrangement caption="Where do the four triangles go?" />);
    const status = screen.getByRole('status');
    const slider = screen.getByRole('slider', { name: 'Rearrange' });
    expect(status).toHaveTextContent('Uncovered area 2');

    fireEvent.change(slider, { target: { value: '60' } });
    expect(status).toHaveTextContent('Moving');
    fireEvent.pointerUp(slider);
    expect(status).toHaveTextContent('Square on the diagonal: area 2');
    expect(status).toHaveTextContent('4 − 4 × ½ = 2');

    fireEvent.keyDown(slider, { key: 'Escape' });
    expect(status).toHaveTextContent('Uncovered area 2');
  });
});
