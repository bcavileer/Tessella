import { Button } from '@/components/ui/button';
import { Dialog, DialogContent, DialogDescription, DialogHeader, DialogTitle, DialogTrigger } from '@/components/ui/dialog';
import { getTiling } from '@/lib/tilings';
import { getTilingEducation } from '@/lib/tilings/tiling-education';
import { TilingProofScope } from '@/components/tiling-proof-scope';
import { lensHref } from '@/lib/book/book-1';
import { BOOK_PATHS } from '@/lib/book/books';
import { PROOF_SCOPE_ANCHOR } from '@/lib/lean-source';
import { TilingState } from '@/types/tiling';

export function TilingAbout({ tilingState }: { tilingState: TilingState }) {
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
          <TilingProofScope
            tiling={tilingState.currentTiling}
            params={tilingState.patternParams}
            returnTo={`${lensHref(BOOK_PATHS.book1.proof, tilingState)}#${PROOF_SCOPE_ANCHOR}`}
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
