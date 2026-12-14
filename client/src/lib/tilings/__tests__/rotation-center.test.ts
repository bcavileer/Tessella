import { describe, expect, it } from 'vitest';
import { INITIAL_STATE, readPermalink, writePermalink } from '@/lib/permalink';
import {
  containsGeometryBounds,
  countVisibleTiles,
  effectivePan,
  generateGeometryAsync,
  geometryVisibleBounds,
  panForRotationCenter,
  rotatePoint,
} from '@/lib/tilings/tiling-algorithms';
import { bbox, boundsIntersect } from '@/lib/tilings/geometry';

describe('rotation center', () => {
  it('keeps the panned pattern center fixed while view-centered rotation moves it', () => {
    const state = { ...INITIAL_STATE, panX: 100, panY: 40, rotation: 90 };
    const angle = state.rotation * Math.PI / 180;
    const patternPan = rotatePoint(effectivePan(state), angle);
    const viewPan = rotatePoint(effectivePan({ ...state, rotationCenter: 'view' }), angle);
    expect(patternPan.x).toBeCloseTo(100);
    expect(patternPan.y).toBeCloseTo(40);
    expect(viewPan.x).toBeCloseTo(-40);
    expect(viewPan.y).toBeCloseTo(100);
  });

  it('preserves the current transform when changing rotation center, including animation phase', () => {
    const state = { ...INITIAL_STATE, panX: 123, panY: -45, rotation: 30,
      motion: { ...INITIAL_STATE.motion, rotate: true, rotationPhase: 0.2 } };
    const pan = panForRotationCenter(state, 'view');
    const switched = { ...state, rotationCenter: 'view' as const, panX: pan.x, panY: pan.y };
    expect(effectivePan(switched).x).toBeCloseTo(effectivePan(state).x);
    expect(effectivePan(switched).y).toBeCloseTo(effectivePan(state).y);
    const restored = panForRotationCenter(switched, 'pattern');
    expect(restored.x).toBeCloseTo(state.panX);
    expect(restored.y).toBeCloseTo(state.panY);
  });

  it('keeps animated geometry bounded at a far pan and detects when it must move', async () => {
    const state = { ...INITIAL_STATE, panX: 1e6,
      motion: { ...INITIAL_STATE.motion, rotate: true } };
    const changed = { ...state, motion: { ...state.motion, rotationPhase: 0.25 } };
    const bounds = geometryVisibleBounds('square', state, 200, 150, 150, 112.5);
    expect(bounds.maxX - bounds.minX).toBeLessThan(700);
    expect((await generateGeometryAsync('square', state, 200, 150, 150, 112.5)).length).toBeLessThan(1000);
    expect(containsGeometryBounds(bounds, geometryVisibleBounds('square', changed, 200, 150))).toBe(false);
  });

  it('shares only the nondefault rotation center', () => {
    const initial = writePermalink(new URL('https://example.com/'), INITIAL_STATE);
    expect(initial.searchParams.has('rotationCenter')).toBe(false);
    const url = writePermalink(initial, { ...INITIAL_STATE, rotationCenter: 'view' });
    expect(url.searchParams.get('rotationCenter')).toBe('view');
    expect(readPermalink(url.search).state.rotationCenter).toBe('view');
  });

  it('keeps visible Penrose tiles when rotation starts at a deep zoom-out', async () => {
    const state = { ...INITIAL_STATE, currentTiling: 'penrose' as const, zoomLevel: 0.1 };
    const animated = { ...state, motion: { ...state.motion, rotate: true } };
    const visible = geometryVisibleBounds('penrose', state, 400, 300);
    const currentTiles = (scene: Awaited<ReturnType<typeof generateGeometryAsync>>) => scene
      .filter(({ tile }) => boundsIntersect(bbox(tile.vertices), visible))
      .map(({ tile }) => JSON.stringify({
        colorIndex: tile.colorIndex,
        vertices: tile.vertices.map(({ x, y }) => `${Math.round(x * 1e4)},${Math.round(y * 1e4)}`).sort(),
      }));
    const still = currentTiles(await generateGeometryAsync('penrose', state, 400, 300, 300, 225));
    const rotated = currentTiles(await generateGeometryAsync('penrose', animated, 400, 300, 300, 225));
    const reference = new Set(still);
    expect(rotated.length).toBe(still.length);
    expect(rotated.filter((tile) => !reference.has(tile)).slice(0, 1)).toEqual([]);
  });

  it('counts tiles overlapping the current rotated viewport', () => {
    const square = (x: number, y: number) => {
      const vertices = [
        { x: x - 5, y: y - 5 }, { x: x + 5, y: y - 5 }, { x: x + 5, y: y + 5 }, { x: x - 5, y: y + 5 },
      ];
      return { tile: { vertices, center: { x, y } }, vertices } as Parameters<typeof countVisibleTiles>[0][number];
    };
    const scene = [square(100, 50), square(203, 50), square(400, 50), square(100, -30)];
    const state = { ...INITIAL_STATE, zoomLevel: 1, panX: 0, panY: 0, rotation: 0, rotationCenter: 'view' as const };
    expect(countVisibleTiles(scene, state, 200, 100)).toBe(2);
    // A quarter turn brings the tile above the view onto its right-hand side.
    expect(countVisibleTiles(scene, { ...state, rotation: 90 }, 200, 100)).toBe(2);
    expect(countVisibleTiles([square(100, -30)], { ...state, rotation: 90 }, 200, 100)).toBe(1);
  });
});
