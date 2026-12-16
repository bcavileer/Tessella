import { expect, test } from '../../fixtures';

test.describe('Chapter 1.1 square-grid symmetry instrument', { tag: ['@book'] }, () => {
  test('supports direct slide, turn pin/angle, and mirror manipulation with release snapping', async ({
    page,
    chapter,
  }) => {
    await chapter.goto('periodic', 'moves-that-change-nothing');
    const figure = chapter.figure;
    const grid = figure.getByRole('img', { name: /Fixed solid square grid/ });
    const status = figure.getByRole('status');

    await expect(status).toContainText('Not a symmetry');
    await expect(figure).toContainText('✓ Aligned');
    await expect(figure).toContainText('✗ Displaced');

    await figure.scrollIntoViewIfNeeded();
    const toPx = (x: number, y: number) =>
      grid.evaluate(
        (el, pt) => {
          const svg = el as unknown as SVGSVGElement;
          const matrix = svg.getScreenCTM();
          if (!matrix) throw new Error('SVG CTM unavailable');
          const point = new DOMPoint(pt.x, pt.y).matrixTransform(matrix);
          return { x: point.x, y: point.y };
        },
        { x, y },
      );

    // Slide: drag tracing sheet directly to complete a whole-tile shift
    const dragStart = await toPx(0, 0);
    const dragEnd = await toPx(0.47, 0.02);
    await page.mouse.move(dragStart.x, dragStart.y);
    await page.mouse.down();
    await page.mouse.move(dragEnd.x, dragEnd.y, { steps: 8 });
    await expect(status).toContainText('Not a symmetry');
    await page.mouse.up();
    await expect(status).toContainText('Symmetry');
    await expect(figure).toContainText('1 tile right');

    // Turn: 90° about a tile centre matches; dragging Pin to edge midpoint displaces corners
    await figure.getByText('Turn', { exact: true }).click();
    await expect(status).toContainText('Symmetry');
    await expect(figure).toContainText('90° about a tile centre');

    const pinStart = await toPx(0.5, 0.5);
    const edgeMid = await toPx(0.5, 0.03);
    await page.mouse.move(pinStart.x, pinStart.y);
    await page.mouse.down();
    await page.mouse.move(edgeMid.x, edgeMid.y, { steps: 8 });
    await page.mouse.up();
    await expect(figure).toContainText('90° about an edge midpoint');
    await expect(status).toContainText('Not a symmetry');
    await expect(figure).toContainText('✓ Aligned');
    await expect(figure).toContainText('✗ Displaced');

    // Keyboard nudge on turn angle slants edges
    const angle = figure.getByRole('slider', { name: 'Turn angle' });
    await angle.focus();
    await angle.press('ArrowLeft');
    await expect(figure).toContainText('✗ Slanted');

    // Mirror: drag mirror line to a grid line
    await figure.getByText('Mirror', { exact: true }).click();
    await expect(status).toContainText('Not a symmetry');
    const mirrorHandle = await toPx(0.5, 0.25);
    const gridLine = await toPx(0.5, 0.03);
    await page.mouse.move(mirrorHandle.x, mirrorHandle.y);
    await page.mouse.down();
    await page.mouse.move(gridLine.x, gridLine.y, { steps: 6 });
    await page.mouse.up();
    await expect(status).toContainText('Symmetry');
    await expect(figure).toContainText('Horizontal mirror on a grid line');
  });
});
