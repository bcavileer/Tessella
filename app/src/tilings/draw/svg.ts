import { TilingType } from '@/tilings/generate/types';
import { effectivePan, renderRotation } from '@/tilings/scene/view-transform';
import { generateSceneAsync, SceneGeometry } from '@/tilings/scene/visible-geometry';
import { RenderOptions } from '@/tilings/scene/state';
import { sceneTileColor } from '@/tilings/scene/color';

export async function renderTilingSvg(
  type: TilingType,
  options: RenderOptions,
  width: number,
  height: number,
  viewWidth = width,
  viewHeight = height,
  padding = 0
): Promise<string> {
  const scene = await generateSceneAsync(type, options, viewWidth, viewHeight, viewWidth * padding, viewHeight * padding);
  const cx = viewWidth / 2;
  const cy = viewHeight / 2;
  const pan = effectivePan(options);
  const polygons = scene.map(({ vertices, color }) =>
    `<polygon points="${vertices.map(({ x, y }) => `${x},${y}`).join(' ')}" fill="${color}"/>`
  ).join('');
  const grid = options.renderStyle.gridVisible
    ? scene.map(({ tile }) => `<polygon points="${tile.vertices.map(({ x, y }) => `${x},${y}`).join(' ')}" fill="none" stroke="${options.renderStyle.gridColor}" stroke-width="${options.renderStyle.gridWidth / options.zoomLevel}" stroke-linejoin="miter" stroke-miterlimit="10"/>`).join('')
    : '';
  return `<svg xmlns="http://www.w3.org/2000/svg" width="${width}" height="${height}" viewBox="0 0 ${viewWidth} ${viewHeight}"><rect width="100%" height="100%" fill="${options.renderStyle.groutColor}"/><g transform="translate(${cx} ${cy}) rotate(${renderRotation(options)}) scale(${options.zoomLevel}) translate(${pan.x - cx} ${pan.y - cy})">${polygons}${grid}</g></svg>`;
}

export async function renderPenroseSvg(
  scene: SceneGeometry[],
  options: RenderOptions,
  width: number,
  height: number,
  viewWidth: number,
  viewHeight: number,
  isCurrent: () => boolean,
): Promise<string | null> {
  const cx = viewWidth / 2;
  const cy = viewHeight / 2;
  const pan = effectivePan(options);
  const origin = scene[0]?.tile.center ?? { x: 0, y: 0 };
  const fills: string[] = [];
  const grid: string[] = [];
  let sliceStart = performance.now();
  for (let i = 0; i < scene.length; i++) {
    if ((i & 127) === 0) {
      if (!isCurrent()) return null;
      if (performance.now() - sliceStart >= 8) {
        await new Promise<void>((resolve) => setTimeout(resolve, 0));
        if (!isCurrent()) return null;
        sliceStart = performance.now();
      }
    }
    const { tile, vertices } = scene[i];
    const points = (values: typeof vertices) =>
      values.map(({ x, y }) => `${x - origin.x},${y - origin.y}`).join(' ');
    fills.push(`<polygon points="${points(vertices)}" fill="${sceneTileColor(options, tile)}"/>`);
    if (options.renderStyle.gridVisible) {
      grid.push(`<polygon points="${points(tile.vertices)}" fill="none" stroke="${options.renderStyle.gridColor}" stroke-width="${options.renderStyle.gridWidth / options.zoomLevel}" stroke-linejoin="miter" stroke-miterlimit="10"/>`);
    }
  }
  if (!isCurrent()) return null;
  return `<svg xmlns="http://www.w3.org/2000/svg" width="${width}" height="${height}" viewBox="0 0 ${viewWidth} ${viewHeight}"><rect width="100%" height="100%" fill="${options.renderStyle.groutColor}"/><g transform="translate(${cx} ${cy}) rotate(${renderRotation(options)}) scale(${options.zoomLevel}) translate(${pan.x - cx + origin.x} ${pan.y - cy + origin.y})">${fills.join('')}${grid.join('')}</g></svg>`;
}
