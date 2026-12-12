import { MotionSettings, RotationCenter } from '@/types/tiling';
import { Button } from '@/components/ui/button';
import { Checkbox } from '@/components/ui/checkbox';
import { Label } from '@/components/ui/label';
import { Select, SelectContent, SelectItem, SelectTrigger, SelectValue } from '@/components/ui/select';
import { Slider } from '@/components/ui/slider';
import { Pause, Play } from 'lucide-react';
import { formatRotationTime, MAX_ANIMATION_SPEED, MIN_ANIMATION_SPEED } from '@/lib/creative';

const SPEED_STEPS = 1000;
const SPEED_RATIO = MAX_ANIMATION_SPEED / MIN_ANIMATION_SPEED;

interface AnimationControlsProps {
  motion: MotionSettings;
  playing: boolean;
  rotationCenter: RotationCenter;
  onRotationCenterChange: (center: RotationCenter) => void;
  onChange: (changes: Partial<MotionSettings>) => void;
  onPlayingChange: (playing: boolean) => void;
}

function SpeedControl({ name, cycle, speed, onChange }: { name: string; cycle: string; speed: number; onChange: (speed: number) => void }) {
  const speedPosition = Math.round(SPEED_STEPS * Math.log(speed / MIN_ANIMATION_SPEED) / Math.log(SPEED_RATIO));
  const duration = formatRotationTime(speed);
  return (
    <div>
      <div className="mb-2 flex flex-wrap items-baseline gap-x-2 text-sm">
        <Label>Speed: {speed}×</Label>
        <span className="text-muted-foreground">1 {cycle} in {duration}</span>
      </div>
      <Slider aria-label={name} thumbShape={name === 'Rotation speed' ? 'triangle' : 'square'} aria-valuetext={`${speed} times; 1 ${cycle} in ${duration}`}
        min={0} max={SPEED_STEPS} step={1} value={[speedPosition]}
        onValueChange={([position]) => onChange(
          Number((MIN_ANIMATION_SPEED * SPEED_RATIO ** (position / SPEED_STEPS)).toPrecision(4)),
        )} />
    </div>
  );
}

function PhaseControl({ name, phase, onChange }: { name: string; phase: number; onChange: (phase: number) => void }) {
  return (
    <div>
      <Label className="mb-2 block text-sm">Phase: {Math.round(phase * 100)}%</Label>
      <Slider aria-label={name} thumbShape={name === 'Rotation phase' ? 'hexagon' : 'triangle'} min={0} max={1} step={0.01} value={[phase]} onValueChange={([value]) => onChange(value)} />
    </div>
  );
}

export function AnimationControls({ motion, playing, rotationCenter, onRotationCenterChange, onChange, onPlayingChange }: AnimationControlsProps) {
  return (
    <div className="space-y-4">
      <div className="flex items-center gap-2">
        <Checkbox id="link-animation" checked={motion.linked} onCheckedChange={(checked) => onChange({ linked: checked === true })} />
        <Label htmlFor="link-animation" className="cursor-pointer">Link rotation and color timing</Label>
      </div>
      <p className="text-xs text-muted-foreground">Linking aligns color timing with rotation.</p>
      <div className="space-y-3">
        <div>
          <Label className="mb-2 block text-sm">Rotation center</Label>
          <Select value={rotationCenter} onValueChange={onRotationCenterChange}>
            <SelectTrigger aria-label="Rotation center"><SelectValue /></SelectTrigger>
            <SelectContent>
              <SelectItem value="pattern">Pattern center</SelectItem>
              <SelectItem value="view">View center</SelectItem>
            </SelectContent>
          </Select>
        </div>
        <div className="flex items-center gap-2">
          <Checkbox id="animate-rotation" checked={motion.rotate} onCheckedChange={(checked) => onChange({ rotate: checked === true })} />
          <Label htmlFor="animate-rotation" className="cursor-pointer">Rotate pattern</Label>
        </div>
        {!motion.linked && (
          <>
            <SpeedControl name="Rotation speed" cycle="rotation" speed={motion.rotationSpeed} onChange={(rotationSpeed) => onChange({ rotationSpeed })} />
            <PhaseControl name="Rotation phase" phase={motion.rotationPhase} onChange={(rotationPhase) => onChange({ rotationPhase })} />
          </>
        )}
      </div>
      <div className="space-y-3">
        <div>
          <Label className="mb-2 block text-sm">Color animation</Label>
          <Select value={motion.colors} onValueChange={(colors: MotionSettings['colors']) => onChange({ colors })}>
            <SelectTrigger aria-label="Color animation" className="h-auto min-h-10 px-[8px] [&>span]:min-w-0 [&>span]:line-clamp-none [&>span]:break-words [&>span]:text-left [&>svg]:shrink-0"><SelectValue /></SelectTrigger>
            <SelectContent>
              <SelectItem value="off">Off</SelectItem>
              <SelectItem value="sync">Synchronized</SelectItem>
              <SelectItem value="staggered">Fiber-optic</SelectItem>
            </SelectContent>
          </Select>
        </div>
        {!motion.linked && (
          <>
            <SpeedControl name="Color speed" cycle="color cycle" speed={motion.colorSpeed} onChange={(colorSpeed) => onChange({ colorSpeed })} />
            <PhaseControl name="Color phase" phase={motion.colorPhase} onChange={(colorPhase) => onChange({ colorPhase })} />
          </>
        )}
      </div>
      {motion.linked && (
        <div className="space-y-3">
          <SpeedControl name="Animation speed" cycle="rotation" speed={motion.rotationSpeed} onChange={(rotationSpeed) => onChange({ rotationSpeed })} />
          <PhaseControl name="Animation phase" phase={motion.rotationPhase} onChange={(rotationPhase) => onChange({ rotationPhase })} />
        </div>
      )}
      <Button type="button" className="w-full" variant="outline"
        disabled={!motion.rotate && motion.colors === 'off'} onClick={() => onPlayingChange(!playing)}>
        {playing ? <Pause className="mr-2 h-4 w-4" /> : <Play className="mr-2 h-4 w-4" />}
        {playing ? 'Pause animation' : 'Play animation'}
      </Button>
      <p className="text-xs text-muted-foreground">Shared links retain playback settings but start at the default animation position.</p>
    </div>
  );
}
