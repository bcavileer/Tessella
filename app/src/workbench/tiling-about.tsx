import { Button } from '@/ui/button';
import { Dialog, DialogContent, DialogDescription, DialogHeader, DialogTitle, DialogTrigger } from '@/ui/dialog';
import { getTiling } from '@/tilings/generate/registry';
import { getTilingEducation } from './tiling-education';
import { TilingProofStatus } from '@/proof/proof-card';
import { stateHref } from '@/catalog/routes';
import { useLocation } from 'wouter';
import { TilingState } from '@/tilings/scene/state';

export function TilingAbout({ tilingState }: { tilingState: TilingState }) {
  const [location] = useLocation();
  const entry = getTiling(tilingState.currentTiling);
  const content = getTilingEducation(tilingState.currentTiling, tilingState.patternParams);

  return (
    <Dialog>
      <DialogTrigger asChild>
        <Button variant="outline" size="sm" aria-label="About this tiling">
          About
        </Button>
      </DialogTrigger>
      <DialogContent className="max-h-[90vh] overflow-y-auto">
        <DialogHeader>
          <DialogTitle>About {entry.name}</DialogTitle>
          <DialogDescription>{content.overview}</DialogDescription>
        </DialogHeader>
        <div className="space-y-4 text-sm text-foreground">
          <p>{content.detail}</p>
          <TilingProofStatus
            tiling={tilingState.currentTiling}
            params={tilingState.patternParams}
            returnTo={stateHref(location, tilingState)}
          />
          <div>
            <h3 className="font-semibold text-foreground">Try this</h3>
            <p>{content.tryThis}</p>
          </div>
          <div>
            <h3 className="font-semibold text-foreground">Further reading</h3>
            <a className="text-primary underline" href={content.source.url} target="_blank" rel="noopener noreferrer">
              {content.source.label} <span className="sr-only">(opens in a new tab)</span>
            </a>
          </div>
        </div>
      </DialogContent>
    </Dialog>
  );
}
