import { Link } from 'wouter';
import { lensHref } from '@/lib/book/book-1';
import { BOOK_PATHS } from '@/lib/book/books';
import { getTilingProofScope } from '@/lib/tilings/tiling-proof-scope';
import { leanSourceHref } from '@/lib/lean-source';
import { PatternParameters, TilingType } from '@/types/tiling';

export function TilingProofScope({
  tiling,
  params,
  returnTo,
}: {
  tiling: TilingType;
  params: PatternParameters;
  returnTo: string;
}) {
  const scope = getTilingProofScope(tiling, params);
  const evidence = [
    ...scope.exactModel.evidence,
    ...scope.runtimeCorrespondence.evidence,
    ...scope.viewportVerified.evidence,
  ];

  return (
    <section aria-label="Formal proof scope" className="space-y-2">
      <h3 className="font-semibold text-foreground">Formal proof scope</h3>
      <p>
        <strong>Exact model:</strong> {scope.exactModel.summary}
      </p>
      <p>
        <strong>Runtime correspondence:</strong> {scope.runtimeCorrespondence.summary}
      </p>
      <p>
        <strong>Viewport verified ({scope.viewportVerified.status}):</strong>{' '}
        {scope.viewportVerified.summary}
      </p>
      <p>
        <strong>Evidence:</strong>{' '}
        {evidence.map((item, index) => (
          <span key={item.label}>
            {index > 0 && '; '}
            <Link className="text-primary underline" href={leanSourceHref(item.path, item.theorem, returnTo)}>
              {item.label}
            </Link>
          </span>
        ))}
      </p>
      <p className="text-muted-foreground">
        <strong>Limits:</strong> {scope.limitations}
      </p>
    </section>
  );
}
