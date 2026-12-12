import { CustomPalette } from '@/types/tiling';
import { Button } from '@/components/ui/button';
import { Label } from '@/components/ui/label';
import { Select, SelectContent, SelectItem, SelectTrigger, SelectValue } from '@/components/ui/select';
import { Slider } from '@/components/ui/slider';
import { ArrowDown, ArrowUp, Plus, Trash2 } from 'lucide-react';

interface PaletteEditorProps {
  palette: CustomPalette;
  onChange: (palette: CustomPalette) => void;
}

export function PaletteEditor({ palette, onChange }: PaletteEditorProps) {
  const update = (changes: Partial<CustomPalette>) => onChange({ ...palette, ...changes });
  const moveColor = (index: number, direction: -1 | 1) => {
    const colors = [...palette.colors];
    const target = index + direction;
    [colors[index], colors[target]] = [colors[target], colors[index]];
    update({ colors });
  };

  return (
    <div className="space-y-3 rounded-md border border-border p-3">
      <div>
        <Label className="text-sm font-medium">Palette colors</Label>
        <div
          aria-label="Palette preview"
          className="mt-2 h-6 rounded border border-border"
          style={{
            background: `linear-gradient(to right, ${palette.style === 'gradient'
              ? palette.colors.join(', ')
              : palette.colors.map((color, index) =>
                `${color} ${index * 100 / palette.colors.length}% ${(index + 1) * 100 / palette.colors.length}%`).join(', ')})`,
          }}
        />
      </div>
      <div className="space-y-2">
        {palette.colors.map((color, index) => (
          <div className="flex flex-wrap items-center gap-1" key={index}>
            <input
              type="color"
              aria-label={`Color ${index + 1}`}
              value={color}
              onChange={(event) => {
                const colors = [...palette.colors];
                colors[index] = event.target.value;
                update({ colors });
              }}
              className="h-[36px] w-[48px] shrink-0 cursor-pointer rounded border border-input bg-card p-1"
            />
            <span className="min-w-[7ch] flex-1 font-mono text-xs">{color.toUpperCase()}</span>
            <Button type="button" variant="ghost" size="icon" className="h-[32px] w-[32px] shrink-0" disabled={index === 0}
              aria-label={`Move color ${index + 1} up`} onClick={() => moveColor(index, -1)}>
              <ArrowUp className="h-4 w-4" />
            </Button>
            <Button type="button" variant="ghost" size="icon" className="h-[32px] w-[32px] shrink-0" disabled={index === palette.colors.length - 1}
              aria-label={`Move color ${index + 1} down`} onClick={() => moveColor(index, 1)}>
              <ArrowDown className="h-4 w-4" />
            </Button>
            <Button type="button" variant="ghost" size="icon" className="h-[32px] w-[32px] shrink-0" disabled={palette.colors.length <= 2}
              aria-label={`Remove color ${index + 1}`} onClick={() => update({ colors: palette.colors.filter((_, i) => i !== index) })}>
              <Trash2 className="h-4 w-4" />
            </Button>
          </div>
        ))}
      </div>
      <Button type="button" variant="outline" size="sm" disabled={palette.colors.length >= 8}
        onClick={() => update({ colors: [...palette.colors, '#ffffff'] })}>
        <Plus className="mr-2 h-4 w-4" /> Add color
      </Button>
      <div>
        <Label className="mb-2 block text-sm">Palette style</Label>
        <Select value={palette.style} onValueChange={(style: CustomPalette['style']) => update({ style })}>
          <SelectTrigger aria-label="Palette style" className="h-auto min-h-10 px-[8px] [&>span]:min-w-0 [&>span]:line-clamp-none [&>span]:break-words [&>span]:text-left [&>svg]:shrink-0"><SelectValue /></SelectTrigger>
          <SelectContent>
            <SelectItem value="swatches">Discrete swatches</SelectItem>
            <SelectItem value="gradient">Smooth gradient</SelectItem>
          </SelectContent>
        </Select>
      </div>
      <div>
        <Label className="mb-2 block text-sm">Color mapping</Label>
        <Select value={palette.mapping} onValueChange={(mapping: CustomPalette['mapping']) => update({ mapping })}>
          <SelectTrigger aria-label="Color mapping" className="h-auto min-h-10 px-[8px] [&>span]:min-w-0 [&>span]:line-clamp-none [&>span]:break-words [&>span]:text-left [&>svg]:shrink-0"><SelectValue /></SelectTrigger>
          <SelectContent>
            <SelectItem value="tile">Stable tile variation</SelectItem>
            <SelectItem value="shape">Tile shape or type</SelectItem>
            <SelectItem value="spatial">Spatial gradient</SelectItem>
          </SelectContent>
        </Select>
        {palette.mapping === 'shape' && (
          <p className="mt-1 text-xs text-muted-foreground">Tiles without shape metadata use stable position-based colors.</p>
        )}
      </div>
      {palette.mapping === 'spatial' && (
        <div className="space-y-3">
          <div>
            <Label className="mb-2 block text-sm">Gradient angle: {palette.angle}°</Label>
            <Slider aria-label="Gradient angle" thumbShape="hexagon" min={0} max={360} step={15} value={[palette.angle]} onValueChange={([angle]) => update({ angle })} />
          </div>
          <div>
            <Label className="mb-2 block text-sm">Gradient repeat: {palette.scale} tiles</Label>
            <Slider aria-label="Gradient repeat" thumbShape="square" min={1} max={100} step={1} value={[palette.scale]} onValueChange={([scale]) => update({ scale })} />
          </div>
        </div>
      )}
    </div>
  );
}
