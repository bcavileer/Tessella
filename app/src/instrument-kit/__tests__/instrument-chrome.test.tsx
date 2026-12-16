import { fireEvent, render, screen } from '@testing-library/react';
import { describe, expect, it, vi } from 'vitest';
import {
  InstrumentFrame,
  InstrumentReadout,
  InstrumentScrubber,
  InstrumentToolbar,
} from '../instrument-chrome';

describe('instrument chrome', () => {
  it('exposes a labelled mode group, monospace scrubber value, and live readout', () => {
    render(
      <InstrumentFrame caption="Drafting test" onReset={() => undefined}>
        <InstrumentToolbar
          label="Motion"
          modes={[{ key: 'turn', label: 'Turn' }, { key: 'mirror', label: 'Mirror' }]}
          value="turn"
          onChange={() => undefined}
          onReset={() => undefined}
        />
        <InstrumentScrubber
          label="Angle"
          value={60}
          min={0}
          max={360}
          format={(value) => `${value}°`}
          onChange={() => undefined}
        />
        <InstrumentReadout summary="60° turn" verdict="Symmetry" explanation="Edges and corners coincide.">
          <span>Exact match</span>
        </InstrumentReadout>
      </InstrumentFrame>,
    );

    expect(screen.getByRole('group', { name: 'Motion' })).toBeInTheDocument();
    expect(screen.getByRole('radio', { name: 'Turn' })).toBeChecked();
    expect(screen.getByRole('slider', { name: 'Angle' })).toHaveAttribute('aria-valuetext', '60°');
    expect(screen.getByRole('status')).toHaveTextContent('Symmetry — Edges and corners coincide.');
  });

  it('resets when Escape is pressed within the instrument', () => {
    const reset = vi.fn();
    render(
      <InstrumentFrame caption="Drafting test" onReset={reset}>
        <button type="button">Control</button>
      </InstrumentFrame>,
    );

    fireEvent.keyDown(screen.getByRole('button', { name: 'Control' }), { key: 'Escape' });
    expect(reset).toHaveBeenCalledOnce();
  });

  it('keeps keyboard range changes continuous instead of snapping on key release', () => {
    const change = vi.fn();
    const release = vi.fn();
    render(
      <InstrumentScrubber
        label="Angle"
        value={90}
        min={0}
        max={360}
        onChange={change}
        onRelease={release}
      />,
    );
    const slider = screen.getByRole('slider', { name: 'Angle' });

    fireEvent.change(slider, { target: { value: '89' } });
    fireEvent.keyUp(slider, { key: 'ArrowLeft' });

    expect(change).toHaveBeenCalledWith(89);
    expect(release).not.toHaveBeenCalled();
  });
});
