import { describe, expect, it } from 'vitest';
import { getTilingProofStatus } from '../tiling-proof-tiers';
import { TILING_REGISTRY } from '@/tilings/generate/registry';
import {
  LEAN_SOURCE_MODULES,
  filterLeanModules,
  groupLeanModules,
  isLeanSourceDocument,
  leanModuleShortName,
  leanSourceHref,
  leanSourceReturnHref,
  leanSourceReturnLabel,
  splitLeanSourceLines,
} from '../lean-source';

describe('Lean source data', () => {
  it('maps published source files to in-site routes and theorem queries', () => {
    expect(leanSourceHref(
      'Tessella/Proofs/Tilings/AmmannBeenker/Polygon.lean',
      'accepted_faces_polygons_tile_plane',
    )).toBe(
      '/source/Tessella.Proofs.Tilings.AmmannBeenker.Polygon?theorem=accepted_faces_polygons_tile_plane',
    );
    expect(() => leanSourceHref('not-published.lean')).toThrow(/not in the published source manifest/);
  });

  it('preserves only an in-site proofs or instrument return location', () => {
    const returnTo = '/proofs';
    const sourceUrl = new URL(leanSourceHref(
      'Tessella/Proofs/Tilings/Penrose/Substitution/Coverage.lean',
      'p2_finite_levels_cover',
      returnTo,
    ), 'https://tessella.invalid');

    expect(sourceUrl.searchParams.get('returnTo')).toBe(returnTo);
    expect(leanSourceReturnHref(sourceUrl.searchParams.get('returnTo'))).toBe(returnTo);
    expect(leanSourceReturnHref('https://outside.example/proofs')).toBe('/proofs');
    expect(leanSourceReturnHref('/books/periodic/instruments/nonexistent')).toBe('/proofs');
    expect(leanSourceReturnLabel(leanSourceReturnHref(returnTo))).toBe('Back to proofs');

    const workbench = '/books/periodic/instruments/workbench?tiling=penrose&penroseType=P2';
    expect(leanSourceReturnHref(workbench)).toBe(workbench);
    expect(leanSourceReturnLabel(workbench)).toBe('Back to instrument');
  });

  it('returns a reader to the chapter that opened the source', () => {
    const chapter = '/books/periodic/chapters/the-360-rule';
    const returnTo = `${chapter}?tiling=triangular&figure=the-360-rule`;
    expect(leanSourceReturnHref(returnTo)).toBe(returnTo);
    expect(leanSourceReturnLabel(returnTo)).toBe('Back to chapter');
    expect(leanSourceReturnHref('/books/periodic/chapters/nope')).toBe('/proofs');
    expect(leanSourceReturnHref(`${chapter}/extra`)).toBe('/proofs');
    expect(leanSourceReturnHref(`https://outside.example${chapter}`)).toBe('/proofs');
  });

  it('round-trips encoded render-style colours and following chapter settings', () => {
    const renderStyle = encodeURIComponent(JSON.stringify({
      gridColor: '#123456',
      groutColor: '#abcdef',
    }));
    const returnTo = `/books/periodic/chapters/the-360-rule?tiling=triangular&figure=the-360-rule&renderStyle=${renderStyle}&rotation=33#proof-boundary`;
    const sourceUrl = new URL(leanSourceHref(
      'Tessella/Proofs/Tilings/Periodic/PointGroup.lean',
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
        const scope = getTilingProofStatus(id, params);
        const evidence = [
          ...scope.exactModel.evidence,
          ...scope.runtimeCorrespondence.evidence,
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

  it('groups modules dynamically by namespace prefix and filters across names and paths', () => {
    const sample = [
      { name: 'Tessella.Proofs.Tilings.Periodic.Symmetry', path: 'Tessella/Proofs/Tilings/Periodic/Symmetry.lean' },
      { name: 'Tessella.Proofs.Tilings.Periodic.Cover', path: 'Tessella/Proofs/Tilings/Periodic/Cover.lean' },
      { name: 'Tessella.Exact.Algebra.ZPhi', path: 'Tessella/Exact/Algebra/ZPhi.lean' },
      { name: 'TopLevel', path: 'TopLevel.lean' },
    ];

    expect(groupLeanModules(sample)).toEqual([
      { namespace: 'Tessella.Exact.Algebra', modules: [sample[2]] },
      { namespace: 'Tessella.Proofs.Tilings.Periodic', modules: [sample[1], sample[0]] },
      { namespace: 'TopLevel', modules: [sample[3]] },
    ]);
    expect(leanModuleShortName(sample[0].name)).toBe('Symmetry');
    expect(leanModuleShortName('TopLevel')).toBe('TopLevel');

    expect(filterLeanModules(sample, '   ')).toEqual(sample);
    expect(filterLeanModules(sample, 'periodic cover')).toEqual([sample[1]]);
    expect(filterLeanModules(sample, 'ZPhi.lean')).toEqual([sample[2]]);
    expect(filterLeanModules(sample, 'periodic nonexistent')).toEqual([]);
  });

  it('validates compact source documents with omitted null fields and sidecar tacticsCount', () => {
    const valid = {
      schemaVersion: 1,
      module: 'Tessella.Exact.Sample',
      path: 'Tessella/Exact/Sample.lean',
      segments: [
        { text: 'theorem', className: 'keyword' },
        { text: ' ' },
        { text: 'foo', className: 'constant', hoverId: 0, tacticId: 0 },
      ],
      declarations: [{ name: 'foo', startLine: 1, endLine: 1 }],
      hovers: [{ kind: 'constant', name: 'foo', signature: 'True' }],
      tacticsCount: 1,
    };
    expect(isLeanSourceDocument(valid, 'Tessella.Exact.Sample')).toBe(true);
    expect(isLeanSourceDocument({ ...valid, tacticsCount: 0 }, 'Tessella.Exact.Sample')).toBe(false);
    expect(isLeanSourceDocument({ ...valid, hovers: [] }, 'Tessella.Exact.Sample')).toBe(false);
  });
});
