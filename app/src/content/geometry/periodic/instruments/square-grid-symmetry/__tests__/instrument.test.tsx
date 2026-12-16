import { fireEvent, render, screen } from '@testing-library/react';
import userEvent from '@testing-library/user-event';
import { describe, expect, it } from 'vitest';
import { SquareGridSymmetry } from '../instrument';

describe('SquareGridSymmetry', () => {
  it('opens visibly offset in Slide mode and reaches an exact symmetry via keyboard nudges', async () => {
    const user = userEvent.setup();
    render(<SquareGridSymmetry caption="When does the moved grid land on itself?" />);

    expect(screen.getByRole('radio', { name: 'Slide' })).toBeChecked();
    expect(screen.getByRole('status')).toHaveTextContent('Not a symmetry');
    expect(screen.getByText('✓ Aligned')).toBeInTheDocument();
    expect(screen.getByText('✗ Displaced')).toBeInTheDocument();

    const slideHandle = screen.getByRole('button', { name: /Slide tracing sheet/ });
    slideHandle.focus();
    for (let i = 0; i < 10; i++) {
      await user.keyboard('{ArrowRight}');
    }

    expect(screen.getByRole('status')).toHaveTextContent('Symmetry');
    expect(screen.getByText('✓ Coincide')).toBeInTheDocument();
    expect(screen.getByText('1 tile right')).toBeInTheDocument();

    await user.click(screen.getByRole('button', { name: 'Reset' }));
    expect(screen.getByRole('status')).toHaveTextContent('Not a symmetry');
    expect(screen.getByText('0.50 tiles right')).toBeInTheDocument();
  });

  it('distinguishes edge-midpoint pin failure from a slanted turn angle in Turn mode', async () => {
    const user = userEvent.setup();
    render(<SquareGridSymmetry caption="Turn test" />);

    await user.click(screen.getByRole('radio', { name: 'Turn' }));
    expect(screen.getByRole('status')).toHaveTextContent('Symmetry');
    expect(screen.getByText('90° about a tile centre')).toBeInTheDocument();

    const pin = screen.getByRole('button', { name: /Move rotation pin/ });
    pin.focus();
    for (let i = 0; i < 10; i++) {
      await user.keyboard('{ArrowUp}');
    }

    expect(screen.getByText('90° about an edge midpoint')).toBeInTheDocument();
    expect(screen.getByRole('status')).toHaveTextContent('Not a symmetry');
    expect(screen.getByText('✓ Aligned')).toBeInTheDocument();
    expect(screen.getByText('✗ Displaced')).toBeInTheDocument();

    const angleSlider = screen.getByRole('slider', { name: 'Turn angle' });
    fireEvent.change(angleSlider, { target: { value: '45' } });
    expect(screen.getByText('✗ Slanted')).toBeInTheDocument();
  });

  it('snaps values near the upper turn-slider endpoint without wrapping to zero', async () => {
    const user = userEvent.setup();
    render(<SquareGridSymmetry caption="Turn endpoint test" />);

    await user.click(screen.getByRole('radio', { name: 'Turn' }));
    const angleSlider = screen.getByRole('slider', { name: 'Turn angle' });
    fireEvent.change(angleSlider, { target: { value: '356' } });
    fireEvent.pointerUp(angleSlider);

    expect(angleSlider).toHaveValue('360');
    expect(screen.getByRole('status')).toHaveTextContent('Symmetry');
  });

  it('supports horizontal and diagonal mirror reflections in Mirror mode', async () => {
    const user = userEvent.setup();
    render(<SquareGridSymmetry caption="Mirror test" />);

    await user.click(screen.getByRole('radio', { name: 'Mirror' }));
    expect(screen.getByRole('status')).toHaveTextContent('Not a symmetry');

    const mirrorHandle = screen.getByRole('button', { name: /Move mirror line/ });
    mirrorHandle.focus();
    for (let i = 0; i < 5; i++) {
      await user.keyboard('{ArrowDown}');
    }
    expect(screen.getByRole('status')).toHaveTextContent('Symmetry');
    expect(screen.getByText('Horizontal mirror through row centres')).toBeInTheDocument();

    const tiltSlider = screen.getByRole('slider', { name: 'Mirror tilt' });
    fireEvent.change(tiltSlider, { target: { value: '45' } });
    expect(screen.getByRole('status')).toHaveTextContent('Symmetry');
    expect(screen.getByText('Diagonal mirror (45°) through corners')).toBeInTheDocument();
  });
});
