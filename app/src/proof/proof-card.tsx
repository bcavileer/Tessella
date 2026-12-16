import { Link } from 'wouter';
import { getTilingProofStatus } from './tiling-proof-tiers';
import { leanSourceHref } from './lean-source';
import { PatternParameters, TilingType } from '@/tilings/generate/types';

export function TilingProofStatus({
  tiling,
  params,
  returnTo,
}: {
  tiling: TilingType;
  params: PatternParameters;
  returnTo: string;
}) {
  const scope = getTilingProofStatus(tiling, params);
  const evidence = [
    ...scope.exactModel.evidence,
    ...scope.runtimeCorrespondence.evidence,
  ];

  return (
    <section aria-label="Proof status" className="space-y-2">
      <h3 className="font-semibold text-foreground">Proof status</h3>
      <p>
        <strong>Exact model:</strong> {scope.exactModel.summary}
      </p>
      <p>
        <strong>Runtime correspondence:</strong> {scope.runtimeCorrespondence.summary}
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
