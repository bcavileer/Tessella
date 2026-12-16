import { TilingState } from '@/tilings/scene/state';
import { PatternParameters } from '@/tilings/generate/types';
import { Label } from '@/ui/label';
import { Slider } from '@/ui/slider';
import { Select, SelectContent, SelectItem, SelectTrigger, SelectValue } from '@/ui/select';
import { getTiling, ParamControl } from '@/tilings/generate/registry';

interface PatternControlsProps {
  tilingState: TilingState;
  onStateChange: (updates: Partial<TilingState>) => void;
  allowedKeys?: readonly (keyof PatternParameters)[];
}

export function PatternControls({ tilingState, onStateChange, allowedKeys }: PatternControlsProps) {
  const { currentTiling, patternParams = {} } = tilingState;
  const entry = getTiling(currentTiling);
  const controls = entry.controls.filter((control) =>
    (!allowedKeys || allowedKeys.includes(control.key)) &&
    (control.visibleWhen?.(patternParams) ?? true)
  );

  if (controls.length === 0) return null;

  const updatePatternParams = (updates: Partial<PatternParameters>) => {
    onStateChange({
      patternParams: { ...patternParams, ...updates }
    });
  };

  const thumbShapes: Partial<Record<keyof PatternParameters, 'square' | 'triangle' | 'hexagon'>> = {
    truncationLevel: 'triangle',
    iterations: 'hexagon',
    phasonX: 'square',
    phasonY: 'hexagon',
  };

  const renderControl = (control: ParamControl) => {
    if (control.kind === 'select') {
      const value = (patternParams[control.key] as string) ?? control.defaultValue;
      return (
        <div key={control.key}>
          <Label className="block text-sm font-medium text-foreground mb-2">
            {control.label}
          </Label>
          <Select
            value={value}
            onValueChange={(v) => updatePatternParams({ [control.key]: v })}
          >
            <SelectTrigger className="w-full" aria-label={control.label}>
              <SelectValue />
            </SelectTrigger>
            <SelectContent>
              {control.options.map((opt) => (
                <SelectItem key={opt.value} value={opt.value}>
                  {opt.label}
                </SelectItem>
              ))}
            </SelectContent>
          </Select>
        </div>
      );
    }
    const value = (patternParams[control.key] as number) ?? control.defaultValue;
    return (
      <div key={control.key}>
        <Label className="block text-sm font-medium text-foreground mb-2">
          {control.label}
        </Label>
        <Slider
          value={[value]}
          onValueChange={(v) => updatePatternParams({ [control.key]: v[0] })}
          min={control.min}
          max={control.max}
          step={control.step}
          className="w-full"
          thumbShape={thumbShapes[control.key] ?? 'square'}
          aria-label={control.label}
        />
        <div className="text-xs text-muted-foreground mt-1">{control.format(value)}</div>
      </div>
    );
  };

  return (
    <div className="px-3 pb-1">
      <div className="px-3 py-4">
        <h3 className="font-display text-base text-foreground mb-3">Pattern Options</h3>
        <div className="space-y-4">{controls.map(renderControl)}</div>
      </div>
    </div>
  );
}
