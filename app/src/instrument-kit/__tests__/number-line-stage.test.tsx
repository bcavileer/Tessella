import { fireEvent, render, screen } from '@testing-library/react';
import { describe, expect, it } from 'vitest';
import { NumberLineStage } from '../number-line-stage';

const targets = [
  { kind: 'irrational', id: 'sqrt2', label: '√2', value: Math.SQRT2 },
  { kind: 'irrational', id: 'phi', label: 'φ', value: (1 + Math.sqrt(5)) / 2 },
] as const;

describe('NumberLineStage', () => {
  it('moves between approximate and exact rational states with keyboard input', () => {
    render(<NumberLineStage caption="Number line" targets={targets} />);
    const position = screen.getByRole('slider', { name: 'Current number-line position' });

    expect(position).toHaveAttribute('aria-valuetext', '1, rational');
    fireEvent.keyDown(position, { key: 'ArrowRight', shiftKey: true });
    expect(screen.getByRole('status')).toHaveTextContent('no exact value is selected');

    fireEvent.keyDown(position, { key: 'ArrowRight' });
    expect(screen.getByRole('status')).toHaveTextContent('4/3 is selected exactly.');

    fireEvent.keyDown(position, { key: 'ArrowRight', shiftKey: true });
    expect(screen.getByRole('status')).toHaveTextContent('The marker names √2; its plotted coordinate is approximate.');
  });

  it('zooms to reveal finer rational ticks and resets the view and point', () => {
    render(<NumberLineStage caption="Number line" targets={targets} />);
    fireEvent.click(screen.getByRole('button', { name: 'Zoom in' }));
    fireEvent.click(screen.getByRole('button', { name: 'Zoom in' }));
    fireEvent.click(screen.getByRole('button', { name: 'Zoom in' }));
    expect(screen.getByText('Fractions through denominator 5')).toBeInTheDocument();

    fireEvent.click(screen.getByRole('button', { name: 'Reset' }));
    expect(screen.getByText('Fractions through denominator 3')).toBeInTheDocument();
    expect(screen.getByRole('slider', { name: 'Current number-line position' }))
      .toHaveAttribute('aria-valuetext', '1, rational');
  });

  it('resets the point and viewport on Escape while focused in the instrument', () => {
    render(<NumberLineStage caption="Number line" targets={targets} />);
    const position = screen.getByRole('slider', { name: 'Current number-line position' });
    fireEvent.keyDown(position, { key: 'ArrowRight' });
    fireEvent.keyDown(position, { key: 'Escape' });

    expect(screen.getByRole('status')).toHaveTextContent('1 is selected exactly.');
  });
});
