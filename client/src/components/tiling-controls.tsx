import { TilingState, ColorScheme, MotionSettings, AnimationPhases, RotationCenter } from '@/types/tiling';
import { Button } from '@/components/ui/button';
import { Label } from '@/components/ui/label';
import { Slider } from '@/components/ui/slider';
import { Select, SelectContent, SelectItem, SelectTrigger, SelectValue } from '@/components/ui/select';
import { Checkbox } from '@/components/ui/checkbox';
import { Input } from '@/components/ui/input';
import { ExportDialog } from '@/components/export-dialog';
import { PaletteEditor } from '@/components/palette-editor';
import { AnimationControls } from '@/components/animation-controls';
import { Accordion, AccordionContent, AccordionItem, AccordionTrigger } from '@/components/ui/accordion';
import { Shuffle, Download, RotateCcw, Minus, Plus, Link } from 'lucide-react';

interface ExportOptions {
  format: 'png' | 'jpg' | 'svg';
  quality?: number;
  width: number;
  height: number;
  useCurrentCanvas: boolean;
}

interface TilingControlsProps {
  tilingState: TilingState;
  onStateChange: (updates: Partial<TilingState>) => void;
  onExportImage: (options: ExportOptions) => void;
  onResetView: () => void;
  onRandomize: () => void;
  onCopyLink: () => void;
  playing: boolean;
  displayedPhase: AnimationPhases;
  onMotionChange: (changes: Partial<MotionSettings>) => void;
  onPlayingChange: (playing: boolean) => void;
  onRotationCenterChange: (center: RotationCenter) => void;
}

export function TilingControls({
  tilingState,
  onStateChange,
  onExportImage,
  onResetView,
  onRandomize,
  onCopyLink,
  playing,
  displayedPhase,
  onMotionChange,
  onPlayingChange,
  onRotationCenterChange
}: TilingControlsProps) {
  const handleZoomChange = (value: number[]) => {
    onStateChange({ zoomLevel: value[0] });
  };

  const handleZoomOut = () => {
    const newZoom = Math.max(0.1, tilingState.zoomLevel - 0.1);
    onStateChange({ zoomLevel: newZoom });
  };

  const handleZoomIn = () => {
    const newZoom = Math.min(5, tilingState.zoomLevel + 0.1);
    onStateChange({ zoomLevel: newZoom });
  };

  const handleColorSchemeChange = (scheme: ColorScheme) => {
    onStateChange({ colorScheme: scheme });
  };

  const handleGridLinesChange = (checked: boolean) => {
    onStateChange({
      renderStyle: { ...tilingState.renderStyle, gridVisible: checked },
    });
  };

  const handleTileSizeChange = (value: number[]) => {
    onStateChange({ tileSize: value[0] });
  };

  const handleRotationChange = (value: number[]) => {
    onStateChange({ rotation: value[0] });
  };

  return (
    <div className="px-3 pb-3">
      <Accordion type="multiple" defaultValue={["view-controls", "appearance", "actions"]} className="w-full space-y-1">
        <AccordionItem value="view-controls" className="border-0 border-t border-border rounded-none">
          <AccordionTrigger className="px-3 py-2 font-display text-base text-foreground hover:text-primary hover:no-underline">
            View
          </AccordionTrigger>
          <AccordionContent className="px-3 pb-3">
            <div className="space-y-4">
              <div>
                <Label className="block text-sm font-medium text-foreground mb-2">Zoom Level</Label>
                <div className="flex items-center space-x-3">
                  <Button
                    variant="outline"
                    size="sm"
                    onClick={handleZoomOut}
                    className="p-2 h-8 w-8"
                    aria-label="Zoom out"
                  >
                    <Minus className="h-3 w-3" />
                  </Button>
                  <div className="flex-1">
                    <Slider
                      value={[tilingState.zoomLevel]}
                      onValueChange={handleZoomChange}
                      min={0.1}
                      max={5}
                      step={0.1}
                      className="w-full"
                      thumbShape="square"
                      aria-label="Zoom Level"
                    />
                  </div>
                  <Button
                    variant="outline"
                    size="sm"
                    onClick={handleZoomIn}
                    className="p-2 h-8 w-8"
                    aria-label="Zoom in"
                  >
                    <Plus className="h-3 w-3" />
                  </Button>
                </div>
                <div className="text-xs text-muted-foreground mt-1">
                  Current: {Math.round(tilingState.zoomLevel * 100)}%
                </div>
              </div>
              <div>
                <Label className="block text-sm font-medium text-foreground mb-2">Rotation</Label>
                <Slider
                  value={[tilingState.rotation]}
                  onValueChange={handleRotationChange}
                  min={0}
                  max={360}
                  step={15}
                  className="w-full"
                  thumbShape="triangle"
                  aria-label="Rotation"
                />
                <div className="text-xs text-muted-foreground mt-1">
                  Angle: {tilingState.rotation}°
                </div>
              </div>
              <Button onClick={onResetView} variant="outline" className="view-action-button h-10 w-full flex-nowrap justify-center whitespace-nowrap">
                <RotateCcw aria-hidden="true" className="h-4 w-4 shrink-0" />
                <span>Reset View</span>
              </Button>
            </div>
          </AccordionContent>
        </AccordionItem>

        {/* Appearance Section */}
        <AccordionItem value="appearance" className="border-0 border-t border-border rounded-none">
          <AccordionTrigger className="px-3 py-2 font-display text-base text-foreground hover:text-primary hover:no-underline">
            Appearance
          </AccordionTrigger>
          <AccordionContent className="px-3 pb-3">
            <div className="space-y-4">
              {/* Color Scheme */}
              <div>
                <Label className="block text-sm font-medium text-foreground mb-2">Color Scheme</Label>
                <Select value={tilingState.colorScheme} onValueChange={handleColorSchemeChange}>
                  <SelectTrigger className="w-full h-auto min-h-10 px-[8px] [&>span]:min-w-0 [&>span]:line-clamp-none [&>span]:break-words [&>span]:text-left [&>svg]:shrink-0" aria-label="Color Scheme">
                    <SelectValue />
                  </SelectTrigger>
                  <SelectContent>
                    <SelectItem value="default">Default</SelectItem>
                    <SelectItem value="rainbow">Rainbow</SelectItem>
                    <SelectItem value="monochrome">Monochrome</SelectItem>
                    <SelectItem value="pastel">Pastel</SelectItem>
                    <SelectItem value="ocean">Ocean Blues</SelectItem>
                    <SelectItem value="sunset">Sunset</SelectItem>
                    <SelectItem value="forest">Forest Greens</SelectItem>
                    <SelectItem value="neon">Neon Bright</SelectItem>
                    <SelectItem value="earth">Earth Tones</SelectItem>
                    <SelectItem value="gradient">Cool to Warm</SelectItem>
                    <SelectItem value="custom">Custom Palette</SelectItem>
                  </SelectContent>
                </Select>
              </div>

              {tilingState.colorScheme === 'custom' && (
                <PaletteEditor palette={tilingState.customPalette} onChange={(customPalette) => onStateChange({ customPalette })} />
              )}

              <div className="grid grid-cols-[1fr_3rem] items-center gap-3">
                <div>
                  <Label htmlFor="grout-color" className="block text-sm font-medium text-foreground">
                    Grout Color
                  </Label>
                  <p className="text-xs text-muted-foreground">The background between tiles</p>
                </div>
                <Input
                  id="grout-color"
                  type="color"
                  value={tilingState.renderStyle.groutColor}
                  onChange={(event) => onStateChange({
                    renderStyle: { ...tilingState.renderStyle, groutColor: event.target.value },
                  })}
                  className="h-9 w-12 cursor-pointer p-1"
                  aria-label="Grout Color"
                />
              </div>

              <div>
                <Label className="block text-sm font-medium text-foreground mb-2">
                  Grout Width
                </Label>
                <Slider
                  value={[tilingState.renderStyle.groutWidth]}
                  onValueChange={(value) => onStateChange({
                    renderStyle: { ...tilingState.renderStyle, groutWidth: value[0] },
                  })}
                  min={0}
                  max={0.4}
                  step={0.02}
                  className="w-full"
                  thumbShape="hexagon"
                  aria-label="Grout Width"
                />
                <div className="text-xs text-muted-foreground mt-1">
                  {Math.round(tilingState.renderStyle.groutWidth * 100)}% tile spacing
                </div>
              </div>

              <div className="border-t border-border pt-4">
                <div className="flex items-center space-x-2">
                  <Checkbox
                    id="gridlines"
                    checked={tilingState.renderStyle.gridVisible}
                    onCheckedChange={handleGridLinesChange}
                  />
                  <Label
                    htmlFor="gridlines"
                    className="text-sm font-medium text-foreground cursor-pointer"
                  >
                    Show Grid Lines
                  </Label>
                </div>
              </div>

              <div className="grid grid-cols-[1fr_3rem] items-center gap-3">
                <div>
                  <Label htmlFor="grid-color" className="block text-sm font-medium text-foreground">
                    Grid Color
                  </Label>
                  <p className="text-xs text-muted-foreground">Independent tile-edge overlay</p>
                </div>
                <Input
                  id="grid-color"
                  type="color"
                  value={tilingState.renderStyle.gridColor}
                  onChange={(event) => onStateChange({
                    renderStyle: { ...tilingState.renderStyle, gridColor: event.target.value },
                  })}
                  className="h-9 w-12 cursor-pointer p-1"
                  aria-label="Grid Color"
                />
              </div>

              <div>
                <Label className="block text-sm font-medium text-foreground mb-2">
                  Grid Width
                </Label>
                <Slider
                  value={[tilingState.renderStyle.gridWidth]}
                  onValueChange={(value) => onStateChange({
                    renderStyle: { ...tilingState.renderStyle, gridWidth: value[0] },
                  })}
                  min={0.25}
                  max={8}
                  step={0.25}
                  className="w-full"
                  thumbShape="square"
                  aria-label="Grid Width"
                />
                <div className="text-xs text-muted-foreground mt-1">
                  {tilingState.renderStyle.gridWidth}px, constant at every zoom
                </div>
              </div>
              <div className="randomize-action">
                <Button
                  onClick={onRandomize}
                  aria-label="Randomize Pattern & Colors"
                  className="view-action-button h-10 w-full flex-nowrap justify-center whitespace-nowrap bg-primary text-xs text-primary-foreground hover:bg-primary/90 sm:text-sm"
                >
                  <Shuffle aria-hidden="true" className="h-4 w-4 shrink-0" />
                  <span className="randomize-full">Randomize Pattern &amp; Colors</span>
                  <span aria-hidden="true" className="randomize-short">Randomize</span>
                </Button>
              </div>
            </div>
          </AccordionContent>
        </AccordionItem>

        <AccordionItem value="animation" className="border-0 border-t border-border rounded-none">
          <AccordionTrigger className="px-3 py-2 font-display text-base text-foreground hover:text-primary hover:no-underline">
            Animation
          </AccordionTrigger>
          <AccordionContent className="px-3 pb-3">
            <AnimationControls motion={{ ...tilingState.motion, ...displayedPhase }} playing={playing} rotationCenter={tilingState.rotationCenter} onRotationCenterChange={onRotationCenterChange} onChange={onMotionChange} onPlayingChange={onPlayingChange} />
          </AccordionContent>
        </AccordionItem>

        <AccordionItem value="advanced-geometry" className="border-0 border-t border-border rounded-none">
          <AccordionTrigger className="px-3 py-2 font-display text-base text-foreground hover:text-primary hover:no-underline">
            Advanced Geometry
          </AccordionTrigger>
          <AccordionContent className="px-3 pb-3">
            <Label className="block text-sm font-medium text-foreground mb-2">Tile Size</Label>
            <Slider
              value={[tilingState.tileSize]}
              onValueChange={handleTileSizeChange}
              min={10}
              max={100}
              step={5}
              className="w-full"
              thumbShape="hexagon"
              aria-label="Tile Size"
            />
            <div className="text-xs text-muted-foreground mt-1">
              Size: {tilingState.tileSize} world units
            </div>
            <p className="text-xs text-muted-foreground mt-1">
              Changes the generated pattern's scale. Use Zoom to explore without changing its geometry.
            </p>
          </AccordionContent>
        </AccordionItem>

        <AccordionItem value="actions" className="border-0 border-t border-border rounded-none">
          <AccordionTrigger className="px-3 py-2 font-display text-base text-foreground hover:text-primary hover:no-underline">
            Export & Share
          </AccordionTrigger>
          <AccordionContent className="px-3 pb-3">
            <div className="space-y-2">
              <ExportDialog onExport={onExportImage}>
                <Button
                  variant="outline"
                  className="w-full h-auto min-h-10 flex-wrap whitespace-normal py-2 border-primary text-primary hover:bg-accent"
                >
                  <Download className="h-4 w-4 mr-2" />
                  Export Image
                </Button>
              </ExportDialog>

              <Button onClick={onCopyLink} variant="outline" className="w-full h-auto min-h-10 flex-wrap whitespace-normal py-2">
                <Link className="h-4 w-4 mr-2" />
                Copy Link
              </Button>

            </div>
          </AccordionContent>
        </AccordionItem>
      </Accordion>
    </div>
  );
}
