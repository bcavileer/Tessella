import { fireEvent, render, screen } from '@testing-library/react';
import { describe, expect, it, vi } from 'vitest';
import { DraftingStage } from '../drafting-stage';

describe('DraftingStage', () => {
  it('resets on Escape and does not bubble the reset to an enclosing instrument frame', () => {
    const reset = vi.fn();
    const parentKeyDown = vi.fn();
    render(
      <div onKeyDown={parentKeyDown}>
        <DraftingStage onKeyReset={reset}>
          <button type="button">Drafting handle</button>
        </DraftingStage>
      </div>,
    );

    fireEvent.keyDown(screen.getByRole('button', { name: 'Drafting handle' }), { key: 'Escape' });

    expect(reset).toHaveBeenCalledOnce();
    expect(parentKeyDown).not.toHaveBeenCalled();
  });
});
