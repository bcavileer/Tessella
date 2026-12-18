import { fireEvent, render, screen } from '@testing-library/react';
import { describe, expect, it } from 'vitest';
import { NearMisses } from '../instrument';

describe('NearMisses', () => {
  it('alternates between falling short and going over', () => {
    render(<NearMisses caption="How close does each fraction come?" />);
    const status = screen.getByRole('status');
    expect(status).toHaveTextContent('Short by one small square');
    expect(status).toHaveTextContent('7² = 49 small squares');

    fireEvent.change(screen.getByRole('slider', { name: 'Approximation' }), { target: { value: '3' } });
    expect(status).toHaveTextContent('Over by one small square');
    expect(status).toHaveTextContent('2 × 12² = 288');
    expect(screen.getByText('Next: (17 + 2 × 12, 17 + 12) = (41, 29)')).toBeInTheDocument();
  });
});
