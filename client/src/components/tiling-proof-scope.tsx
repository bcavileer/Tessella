import { getTilingProofScope } from '@/lib/tilings/tiling-proof-scope';
import { PatternParameters, TilingType } from '@/types/tiling';

export function TilingProofScope({
  tiling,
  params,
}: {
  tiling: TilingType;
  params: PatternParameters;
}) {
  const scope = getTilingProofScope(tiling, params);

  return (
    <section aria-label="Formal proof scope" className="space-y-2">
      <h3 className="font-semibold text-foreground">Formal proof scope</h3>
      <p>{scope.summary}</p>
      <p>
        <strong>Evidence:</strong>{' '}
        {scope.evidence.map((item, index) => (
          <span key={item.label}>
            {index > 0 && '; '}
            <a className="text-primary underline" href={item.href} target="_blank" rel="noopener noreferrer">
              {item.label}
              <span className="sr-only"> (opens in a new tab)</span>
            </a>
          </span>
        ))}
      </p>
      <p className="text-muted-foreground">
        <strong>Limits:</strong> {scope.limitations}
      </p>
    </section>
  );
}
