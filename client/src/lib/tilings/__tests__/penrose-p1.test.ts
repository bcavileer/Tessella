import { describe, expect, it } from 'vitest';
import { Bounds } from '../geometry';
import { generateP1, p1Outline } from '../penrose-p1';
import { penroseTiling } from '../penrose';
import { anglesMatch, checkCoverage, polygonAngles } from './helpers';

const BOUNDS: Bounds = { minX: -300, minY: -300, maxX: 300, maxY: 300 };
const CORE: Bounds = { minX: -200, minY: -200, maxX: 200, maxY: 200 };

// Interior angles as reported by acos (reflex angles appear as 360 − x).
const PENT = [108, 108, 108, 108, 108];
const STAR = [36, 36, 36, 36, 36, 108, 108, 108, 108, 108];
const BOAT = [36, 36, 36, 108, 108, 144, 144];
const DIAMOND = [36, 36, 144, 144];

describe('Penrose P1 tiling', () => {
  it('matches the modeled pentagon and diamond outlines and edge lengths', () => {
    for (const { c, rot, s } of [
      { c: { x: 0, y: 0 }, rot: 0, s: 1 },
      { c: { x: 123, y: -87 }, rot: 37, s: 40 },
      { c: { x: -250, y: 140 }, rot: -126, s: 75 },
    ]) {
      for (const type of ['pent', 'diamond'] as const) {
        const vertices = p1Outline({ type, c, rot, s });
        const rotation = (rot * Math.PI) / 180;
        const radii = type === 'pent'
          ? Array.from({ length: 5 }, () => s / (2 * Math.sin(Math.PI / 5)))
          : [s * Math.cos(Math.PI / 10), s * Math.sin(Math.PI / 10),
            s * Math.cos(Math.PI / 10), s * Math.sin(Math.PI / 10)];
        const step = type === 'pent' ? 2 * Math.PI / 5 : Math.PI / 2;
        expect(vertices).toHaveLength(radii.length);
        for (let i = 0; i < vertices.length; i++) {
          const angle = rotation + i * step;
          const point = vertices[i];
          const next = vertices[(i + 1) % vertices.length];
          expect(point.x).toBeCloseTo(c.x + radii[i] * Math.cos(angle), 9);
          expect(point.y).toBeCloseTo(c.y + radii[i] * Math.sin(angle), 9);
          expect((next.x - point.x) ** 2 + (next.y - point.y) ** 2).toBeCloseTo(s * s, 8);
        }
      }
    }
  });

  it('matches the modeled star radii, edge lengths and turn directions', () => {
    const phi = (1 + Math.sqrt(5)) / 2;
    for (const { c, rot, s } of [
      { c: { x: 0, y: 0 }, rot: 0, s: 1 },
      { c: { x: 123, y: -87 }, rot: 37, s: 40 },
      { c: { x: -250, y: 140 }, rot: -126, s: 75 },
    ]) {
      const vertices = p1Outline({ type: 'star', c, rot, s });
      const radius = s / (2 * Math.sin(Math.PI / 5));
      for (let k = 0; k < 5; k++) {
        for (const [offset, scale] of [[0, phi], [1, 1 / phi]] as const) {
          const angle = (rot * Math.PI) / 180 + (2 * k + offset) * Math.PI / 5;
          const point = vertices[2 * k + offset];
          expect(point.x).toBeCloseTo(c.x + radius * scale * Math.cos(angle), 9);
          expect(point.y).toBeCloseTo(c.y + radius * scale * Math.sin(angle), 9);
        }
      }
      for (let i = 0; i < vertices.length; i++) {
        const previous = vertices[(i + vertices.length - 1) % vertices.length];
        const point = vertices[i];
        const next = vertices[(i + 1) % vertices.length];
        const dx = next.x - point.x;
        const dy = next.y - point.y;
        expect(dx * dx + dy * dy).toBeCloseTo(s * s, 8);
        const turn = (point.x - previous.x) * (next.y - previous.y) -
          (point.y - previous.y) * (next.x - previous.x);
        if (i % 2 === 0) expect(turn).toBeGreaterThan(0);
        else expect(turn).toBeLessThan(0);
      }
    }
  });

  it('matches the modeled boat outline and edge lengths', () => {
    const phi = (1 + Math.sqrt(5)) / 2;
    for (const { c, rot, s } of [
      { c: { x: 0, y: 0 }, rot: 0, s: 1 },
      { c: { x: 123, y: -87 }, rot: 37, s: 40 },
      { c: { x: -250, y: 140 }, rot: -126, s: 75 },
    ]) {
      const vertices = p1Outline({ type: 'boat', c, rot, s });
      const radius = s / (2 * Math.sin(Math.PI / 5));
      const offsets = [-2, -1, 0, 1, 2, 3, -3];
      const scales = [phi, 1 / phi, phi, 1 / phi, phi, 1 / phi, 1 / phi];
      expect(vertices).toHaveLength(offsets.length);
      for (let i = 0; i < vertices.length; i++) {
        const angle = (rot * Math.PI) / 180 + offsets[i] * Math.PI / 5;
        const point = vertices[i];
        const next = vertices[(i + 1) % vertices.length];
        expect(point.x).toBeCloseTo(c.x + radius * scales[i] * Math.cos(angle), 9);
        expect(point.y).toBeCloseTo(c.y + radius * scales[i] * Math.sin(angle), 9);
        expect((next.x - point.x) ** 2 + (next.y - point.y) ** 2).toBeCloseTo(s * s, 8);
      }
    }
  });

  it('covers the plane without gaps or overlaps', () => {
    const tiles = generateP1(BOUNDS, 40, 4);
    expect(tiles.length).toBeGreaterThan(50);
    const coverage = checkCoverage(tiles, CORE, 1500);
    expect(coverage.sampled).toBeGreaterThan(800);
    expect(
      coverage.gaps,
      `gaps e.g. ${JSON.stringify(coverage.gaps[0])}`
    ).toHaveLength(0);
    expect(
      coverage.overlaps,
      `overlaps e.g. ${JSON.stringify(coverage.overlaps[0])}`
    ).toHaveLength(0);
  });

  it('contains all four tile shapes with correct angles', () => {
    const tiles = generateP1(BOUNDS, 40, 4);
    const counts = { pent: 0, star: 0, boat: 0, diamond: 0 };
    for (const t of tiles) {
      const angles = polygonAngles(t.vertices);
      if (t.vertices.length === 5 && anglesMatch(angles, PENT, 0.1)) counts.pent++;
      else if (t.vertices.length === 10 && anglesMatch(angles, STAR, 0.1)) counts.star++;
      else if (t.vertices.length === 7 && anglesMatch(angles, BOAT, 0.1)) counts.boat++;
      else if (t.vertices.length === 4 && anglesMatch(angles, DIAMOND, 0.1)) counts.diamond++;
      else throw new Error(`unrecognized tile: ${t.vertices.length} vertices, angles ${angles.map((a) => a.toFixed(1))}`);
    }
    expect(counts.pent).toBeGreaterThan(20);
    expect(counts.star).toBeGreaterThan(0);
    expect(counts.boat).toBeGreaterThan(0);
    expect(counts.diamond).toBeGreaterThan(0);
  });

  it('is reachable through the registry entry', () => {
    const tiles = penroseTiling.generate(BOUNDS, 40, {
      penroseType: 'P1',
      iterations: 4,
    });
    expect(tiles.length).toBeGreaterThan(50);
    // P1 tiles are pentagons/stars/boats/diamonds — not rhombi.
    expect(tiles.some((t) => t.vertices.length === 5)).toBe(true);
  });
});
