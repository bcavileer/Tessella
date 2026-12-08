import { TilingType } from '@/types/tiling';
import { effectivePan, generateScene, renderRotation, RenderOptions } from './tiling-algorithms';

export function renderTilingSvg(
  type: TilingType,
  options: RenderOptions,
  width: number,
  height: number,
  viewWidth = width,
  viewHeight = height,
  padding = 0
): string {
  const scene = generateScene(type, options, viewWidth, viewHeight, viewWidth * padding, viewHeight * padding);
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
