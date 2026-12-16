import { fireEvent, render, screen } from '@testing-library/react';
import { afterEach, describe, expect, it, vi } from 'vitest';
import { DraftingStage } from '../drafting-stage';
import { MotionOverlay } from '../motion-overlay';

class TestDOMPoint {
  constructor(
    readonly x: number,
    readonly y: number,
  ) {}

  matrixTransform() {
    return { x: this.x, y: this.y };
  }
}

afterEach(() => {
  vi.unstubAllGlobals();
});

describe('MotionOverlay', () => {
  it('focuses a dragged sheet so Escape releases capture and resets the instrument', () => {
    const reset = vi.fn();
    const onSheetDrag = vi.fn();
    const releasePointerCapture = vi.fn();
    render(
      <DraftingStage onKeyReset={reset}>
        <MotionOverlay
          description="Movable grid"
          viewBox="0 0 10 10"
          referenceGeometry={null}
          movedGeometry={null}
          transform=""
          annotations={null}
          onSheetDrag={onSheetDrag}
        />
      </DraftingStage>,
    );

    vi.stubGlobal('DOMPoint', TestDOMPoint);
    const svg = screen.getByRole('img', { name: 'Movable grid' });
    Object.defineProperty(svg, 'getScreenCTM', {
      configurable: true,
      value: () => ({ inverse: () => ({}) }),
    });
    Object.defineProperties(svg, {
      setPointerCapture: { configurable: true, value: vi.fn() },
      hasPointerCapture: { configurable: true, value: () => true },
      releasePointerCapture: { configurable: true, value: releasePointerCapture },
    });

    fireEvent.pointerDown(svg, { button: 0, pointerId: 17, clientX: 12, clientY: 20 });

    expect(svg).toHaveFocus();
    expect(onSheetDrag).toHaveBeenCalledWith(expect.objectContaining({ phase: 'start' }));
    fireEvent.keyDown(svg, { key: 'Escape' });

    expect(reset).toHaveBeenCalledOnce();
    expect(releasePointerCapture).toHaveBeenCalledWith(17);
  });
});
