import { getTiling } from '@/tilings/generate/registry';
import { COLOR_SCHEMES } from '@/tilings/scene/state';
import { RenderStyle, TilingState } from '@/tilings/scene/state';

function chooseDifferent<T>(values: readonly T[], current: T): T {
  if (!values.length) throw new Error('Cannot randomize an empty list of options.');
  const alternatives = values.filter((value) => value !== current);
  const choices = alternatives.length ? alternatives : values;
  return choices[Math.floor(Math.random() * choices.length)];
}

const RENDER_STYLES: readonly RenderStyle[] = [
  {
    groutColor: '#f9fafb',
    groutWidth: 0,
    gridVisible: false,
    gridColor: '#6b7280',
    gridWidth: 0.75,
  },
  {
    groutColor: '#14213d',
    groutWidth: 0.1,
    gridVisible: true,
    gridColor: '#64748b',
    gridWidth: 0.75,
  },
  {
    groutColor: '#fff7ed',
    groutWidth: 0.16,
    gridVisible: true,
    gridColor: '#7c2d12',
    gridWidth: 1,
  },
  {
    groutColor: '#082f49',
    groutWidth: 0.12,
    gridVisible: true,
    gridColor: '#fbbf24',
    gridWidth: 1.25,
  },
  {
    groutColor: '#f0fdf4',
    groutWidth: 0.2,
    gridVisible: false,
    gridColor: '#14532d',
    gridWidth: 0.5,
  },
  {
    groutColor: '#111827',
    groutWidth: 0.08,
    gridVisible: true,
    gridColor: '#d1d5db',
    gridWidth: 0.5,
  },
];

function differentRenderStyle(current: RenderStyle): RenderStyle {
  const alternatives = RENDER_STYLES.filter(
    (style) => JSON.stringify(style) !== JSON.stringify(current)
  );
  const selected = alternatives.length ? alternatives[Math.floor(Math.random() * alternatives.length)] : RENDER_STYLES[0];
  return { ...selected };
}

export function randomizeTiling(state: TilingState): Partial<TilingState> {
  let patternParams = { ...state.patternParams };
  for (const control of getTiling(state.currentTiling).controls) {
    if (control.visibleWhen && !control.visibleWhen(patternParams)) continue;
    if (control.kind === 'select') {
      const current = patternParams[control.key] ?? control.defaultValue;
      const value = chooseDifferent(control.options.map((option) => option.value), current);
      patternParams = { ...patternParams, [control.key]: value };
    } else {
      const values = Array.from(
        { length: Math.round((control.max - control.min) / control.step) + 1 },
        (_, index) => Number((control.min + index * control.step).toFixed(10))
      );
      const current = patternParams[control.key] ?? control.defaultValue;
      const value = chooseDifferent(values, current);
      patternParams = { ...patternParams, [control.key]: value };
    }
  }
  return {
    colorScheme: chooseDifferent(COLOR_SCHEMES, state.colorScheme),
    renderStyle: differentRenderStyle(state.renderStyle),
    patternParams,
  };
}
