import { Button } from '@/components/ui/button';
import { Dialog, DialogContent, DialogDescription, DialogHeader, DialogTitle, DialogTrigger } from '@/components/ui/dialog';

export function LearningGuide() {
  return (
    <Dialog>
      <DialogTrigger asChild>
        <Button variant="outline" size="sm">Learning guide</Button>
      </DialogTrigger>
      <DialogContent className="max-h-[90dvh] max-w-3xl overflow-y-auto">
        <DialogHeader className="border-b border-border pb-5">
          <p className="font-mono text-[10px] uppercase tracking-[0.18em] text-primary">Tessella / the mathematics</p>
          <DialogTitle>Beyond the pattern</DialogTitle>
          <DialogDescription>Learning guide coming soon.</DialogDescription>
        </DialogHeader>
      </DialogContent>
    </Dialog>
  );
}
