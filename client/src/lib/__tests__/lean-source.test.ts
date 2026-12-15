import { describe, expect, it } from 'vitest';
import { getTilingProofScope } from '../tilings/tiling-proof-scope';
import { TILING_REGISTRY } from '../tilings';
import {
  LEAN_SOURCE_MODULES,
  leanSourceHref,
  leanSourceReturnHref,
  leanSourceReturnLabel,
  splitLeanSourceLines,
} from '../lean-source';

describe('Lean source data', () => {
  it('maps published source files to in-site routes and theorem queries', () => {
    expect(leanSourceHref(
      'TessellaProofs/AmmannBeenker/Polygon.lean',
      'accepted_faces_polygons_tile_plane',
    )).toBe(
      '/source/TessellaProofs.AmmannBeenker.Polygon?theorem=accepted_faces_polygons_tile_plane',
    );
    expect(() => leanSourceHref('not-published.lean')).toThrow(/not in the published source manifest/);
  });

  it('preserves only an in-site Proof Scope return location', () => {
    const returnTo = '/book-1/proof?tiling=penrose&penroseType=P2&figure=3.2#proof-evidence';
    const sourceUrl = new URL(leanSourceHref(
      'TessellaProofs/Penrose/Coverage.lean',
      'p2_finite_levels_cover',
      returnTo,
    ), 'https://tessella.invalid');

    expect(sourceUrl.searchParams.get('returnTo')).toBe(returnTo);
    expect(leanSourceReturnHref(sourceUrl.searchParams.get('returnTo'))).toBe(returnTo);
    expect(leanSourceReturnHref('https://outside.example/book-1/proof')).toBe('/book-1/proof');
    expect(leanSourceReturnHref('/book-1/explore')).toBe('/book-1/proof');
    expect(leanSourceReturnLabel(leanSourceReturnHref(returnTo))).toBe('Back to Proof Scope');
  });

  it('returns a reader to the Book 1 chapter that opened the source', () => {
    const returnTo = '/book-1/chapter/3.5?tiling=ammann-beenker&figure=3.5';
    expect(leanSourceReturnHref(returnTo)).toBe(returnTo);
    expect(leanSourceReturnLabel(returnTo)).toBe('Back to chapter');
    expect(leanSourceReturnHref('/book-1/chapter/9.9')).toBe('/book-1/proof');
    expect(leanSourceReturnHref('/book-1/chapter/3.5/extra')).toBe('/book-1/proof');
    expect(leanSourceReturnHref('https://outside.example/book-1/chapter/3.5')).toBe('/book-1/proof');
  });

  it('round-trips encoded render-style colours and following chapter settings', () => {
    const renderStyle = encodeURIComponent(JSON.stringify({
      gridColor: '#123456',
      groutColor: '#abcdef',
    }));
    const returnTo = `/book-1/chapter/1.7?tiling=triangular&figure=1.7&renderStyle=${renderStyle}&rotation=33#proof-boundary`;
    const sourceUrl = new URL(leanSourceHref(
      'TessellaProofs/Periodic/PointGroup.lean',
      'triangular_point_group_action',
      returnTo,
    ), 'https://tessella.invalid');

    expect(leanSourceReturnHref(sourceUrl.searchParams.get('returnTo'))).toBe(returnTo);
  });

  it('publishes the modules needed by every current proof-scope evidence link', () => {
    for (const { id } of TILING_REGISTRY) {
      for (const params of [
        {},
        { penroseType: 'P1' as const },
        { penroseType: 'P2' as const },
        { penroseType: 'P3' as const },
        { ammannConstruction: 'multigrid' as const },
      ]) {
        const scope = getTilingProofScope(id, params);
        const evidence = [
          ...scope.exactModel.evidence,
          ...scope.runtimeCorrespondence.evidence,
          ...scope.viewportVerified.evidence,
        ];
        for (const item of evidence) {
          expect(LEAN_SOURCE_MODULES.some((entry) => entry.path === item.path), item.path).toBe(true);
        }
      }
    }
  });

  it('splits token segments into lines without changing the source text', () => {
    const segments = [
      { text: 'def ', className: 'keyword' },
      { text: 'answer', className: 'constant' },
      { text: ' := 42\n-- exact\n', className: null },
    ];
    const lines = splitLeanSourceLines(segments);

    expect(lines.map((line) => line.map((segment) => segment.text).join('')).join('\n'))
      .toBe('def answer := 42\n-- exact');
    expect(lines[0][0]).toEqual({ text: 'def ', className: 'keyword' });
    expect(lines).toHaveLength(2);
  });
});
