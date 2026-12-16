import { useRef, useState } from 'react';
import { Link } from 'wouter';
import { PatternControls } from '@/tilings/viewer/pattern-controls';
import { TilingCanvas } from '@/tilings/viewer/tiling-canvas';
import { TilingPicker } from '@/tilings/viewer/tiling-picker';
import { Button } from '@/ui/button';
import { Label } from '@/ui/label';
import { Select, SelectContent, SelectItem, SelectTrigger, SelectValue } from '@/ui/select';
import { Slider } from '@/ui/slider';
import { instrumentHref } from '@/catalog/routes';
import { figureToTilingState } from '@/catalog/lookup';
import { readRendererSelection } from '@/tilings/draw/gpu/runtime';
import type { Figure, ViewControlKey } from '@/content/types';
import type { AnimationPhases, ColorScheme, TilingState } from '@/tilings/scene/state';
import type { PatternParameters } from '@/tilings/generate/types';
import type { Dispatch, SetStateAction } from 'react';

const VIEW_CONTROLS: ReadonlySet<string> = new Set<ViewControlKey>(['tiling', 'rotation', 'colorScheme']);

const COLOR_SCHEME_LABELS: Record<Exclude<ColorScheme, 'custom'>, string> = {
  default: 'Default',
  rainbow: 'Rainbow',
  monochrome: 'Monochrome',
  pastel: 'Pastel',
  ocean: 'Ocean Blues',
  sunset: 'Sunset',
  forest: 'Forest Greens',
  neon: 'Neon Bright',
  earth: 'Earth Tones',
  gradient: 'Cool to Warm',
};

export function ChapterFigure({
  bookSlug,
  chapterName,
  number,
  title,
  figure,
  tilingState,
  onTilingStateChange,
}: {
  bookSlug: string;
  chapterName: string;
  number: string;
  title: string;
  figure: Figure;
  tilingState: TilingState;
  onTilingStateChange: Dispatch<SetStateAction<TilingState>>;
}) {
  const [renderingError, setRenderingError] = useState<string | null>(null);
  const [rendererSelection] = useState(readRendererSelection);
  const animationPhaseRef = useRef<AnimationPhases>({
    rotationPhase: tilingState.motion.rotationPhase,
    colorPhase: tilingState.motion.colorPhase,
  });
  const patternControls = figure.controls.filter(
    (key): key is keyof PatternParameters => !VIEW_CONTROLS.has(key),
  );
  const showRotation = figure.controls.includes('rotation');
  const showColorScheme = figure.controls.includes('colorScheme');
  const hasControls = figure.controls.length > 0;

  const updateTilingState = (updates: Partial<TilingState>) => {
    onTilingStateChange((current) => ({
      ...current,
      ...updates,
      patternParams: updates.patternParams
        ? { ...current.patternParams, ...updates.patternParams }
        : current.patternParams,
      motion: updates.motion ? { ...current.motion, ...updates.motion } : current.motion,
      renderStyle: updates.renderStyle
        ? { ...current.renderStyle, ...updates.renderStyle }
        : current.renderStyle,
    }));
  };

  const updateAnimationPhase = (phases: AnimationPhases) => {
    animationPhaseRef.current = phases;
    onTilingStateChange((current) => ({
      ...current,
      motion: { ...current.motion, ...phases },
    }));
  };

  const reset = () => {
    setRenderingError(null);
    onTilingStateChange(figureToTilingState(figure));
  };

  return (
    <figure className="overflow-hidden rounded-lg border border-border bg-card">
      <figcaption className="border-b border-border px-4 py-3 text-sm text-muted-foreground">
        {figure.caption}
      </figcaption>
      <div
        role="group"
        aria-label={`Interactive figure ${number}: ${title}`}
        className="grid min-w-0 lg:grid-cols-[minmax(14rem,18rem)_minmax(0,1fr)]"
      >
        {hasControls && (
          <section aria-label="Figure controls" className="border-b border-border p-3 lg:border-b-0 lg:border-r">
            {figure.controls.includes('tiling') && (
              <div className="space-y-2 pb-4">
                <h3 className="font-display text-base">Pattern</h3>
                <TilingPicker
                  currentTiling={tilingState.currentTiling}
                  onTilingSelect={(currentTiling) => updateTilingState({ currentTiling })}
                />
              </div>
            )}
            {showRotation && (
              <div className="space-y-2 pb-4">
                <Label className="block text-sm font-medium">Rotation</Label>
                <Slider
                  value={[tilingState.rotation]}
                  onValueChange={([rotation]) => updateTilingState({ rotation })}
                  min={0}
                  max={360}
                  step={3}
                  thumbShape="triangle"
                  aria-label="Rotation"
                />
                <p className="text-xs text-muted-foreground">Angle: {tilingState.rotation}°</p>
              </div>
            )}
            {showColorScheme && (
              <div className="space-y-2 pb-4">
                <Label className="block text-sm font-medium">Colour scheme</Label>
                <Select
                  value={tilingState.colorScheme}
                  onValueChange={(colorScheme: ColorScheme) => updateTilingState({ colorScheme })}
                >
                  <SelectTrigger aria-label="Colour scheme" className="w-full">
                    <SelectValue />
                  </SelectTrigger>
                  <SelectContent>
                    {Object.entries(COLOR_SCHEME_LABELS).map(([value, label]) => (
                      <SelectItem key={value} value={value}>{label}</SelectItem>
                    ))}
                  </SelectContent>
                </Select>
              </div>
            )}
            {patternControls.length > 0 && (
              <PatternControls
                tilingState={tilingState}
                onStateChange={updateTilingState}
                allowedKeys={patternControls}
              />
            )}
          </section>
        )}
        <div className="h-[24rem] min-h-72 min-w-0 bg-background">
          <TilingCanvas
            tilingState={tilingState}
            onStateChange={updateTilingState}
            playing={tilingState.playing}
            animationPhaseRef={animationPhaseRef}
            onAnimationPhase={updateAnimationPhase}
            onAnimationError={setRenderingError}
            rendererSelection={rendererSelection}
            showOverlayControls={false}
            className="h-full"
          />
        </div>
      </div>
      {renderingError && (
        <p role="alert" className="border-t border-border px-4 py-2 text-sm text-destructive">
          {renderingError}
        </p>
      )}
      <div className="flex flex-wrap items-center justify-between gap-3 border-t border-border p-3">
        <Button type="button" variant="outline" size="sm" onClick={reset}>
          Reset to figure
        </Button>
        <nav aria-label={`Figure ${number} links`} className="flex flex-wrap gap-3 text-sm">
          <Link
            href={instrumentHref('tiling-workbench', tilingState, { book: bookSlug, figure: chapterName })}
            className="text-primary underline underline-offset-4 focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring"
          >
            Open in Workbench
          </Link>
        </nav>
      </div>
    </figure>
  );
}
