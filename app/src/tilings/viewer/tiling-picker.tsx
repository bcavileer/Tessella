import { TilingType } from "@/tilings/generate/types";
import * as SelectPrimitive from "@radix-ui/react-select";
import {
  Select,
  SelectContent,
  SelectGroup,
  SelectItem,
  SelectLabel,
  SelectSeparator,
} from "@/ui/select";
import {
  ChevronDown,
  Grid3X3,
  Triangle,
  Hexagon,
  Square,
  Pentagon,
  Star,
  Sparkles,
  Grid2X2,
  Circle,
} from "lucide-react";
import { TILING_REGISTRY } from "@/tilings/generate/registry";

const TILING_ICONS: Record<TilingType, React.ComponentType<{ className?: string }>> = {
  square: Grid3X3,
  triangular: Triangle,
  hexagonal: Hexagon,
  "truncated-square": Square,
  trihexagonal: Pentagon,
  "elongated-triangular": Triangle,
  "snub-hexagonal": Hexagon,
  "truncated-hexagonal": Circle,
  "snub-square": Star,
  rhombitrihexagonal: Hexagon,
  "truncated-trihexagonal": Circle,
  penrose: Sparkles,
  "ammann-beenker": Grid2X2,
};

const CATEGORIES = [
  { id: "Regular", label: "Regular" },
  { id: "Semi-Regular", label: "Semi-regular" },
  { id: "Non-Periodic", label: "Non-periodic" },
] as const;

interface TilingPickerProps {
  currentTiling: TilingType;
  onTilingSelect: (tiling: TilingType) => void;
  className?: string;
}

export function TilingPicker({ currentTiling, onTilingSelect, className }: TilingPickerProps) {
  const current = TILING_REGISTRY.find((tiling) => tiling.id === currentTiling);

  return (
    <Select value={currentTiling} onValueChange={(value) => onTilingSelect(value as TilingType)}>
      <SelectPrimitive.Trigger
        aria-label={`Pattern: ${current?.name ?? "Unknown"}`}
        className={`group -ml-1.5 inline-flex max-w-full items-center gap-1.5 rounded-md px-1.5 text-left hover:bg-accent focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring data-[state=open]:bg-accent ${className ?? ""}`}
      >
        <span className="truncate">{current?.name ?? "Unknown Tiling"}</span>
        <ChevronDown className="h-5 w-5 shrink-0 text-muted-foreground transition-transform group-data-[state=open]:rotate-180" />
      </SelectPrimitive.Trigger>
      <SelectContent align="start" className="max-h-[min(32rem,var(--radix-select-content-available-height))] w-80">
        {CATEGORIES.map((category, index) => (
          <SelectGroup key={category.id}>
            {index > 0 && <SelectSeparator />}
            <SelectLabel className="pl-2 font-mono text-[10px] font-normal uppercase tracking-wider text-muted-foreground">
              {category.label}
            </SelectLabel>
            {TILING_REGISTRY.filter((tiling) => tiling.category === category.id).map((tiling) => {
              const Icon = TILING_ICONS[tiling.id] ?? Grid3X3;
              return (
                <SelectItem key={tiling.id} value={tiling.id} textValue={tiling.name} className="py-2 [&>span:last-child]:flex-1">
                  <span className="flex w-full items-center gap-2.5 whitespace-nowrap">
                    <Icon className="h-4 w-4 shrink-0 text-muted-foreground" />
                    <span className="text-sm">{tiling.name}</span>
                    <span className="ml-auto pl-3 font-mono text-xs text-muted-foreground">{tiling.notation}</span>
                  </span>
                </SelectItem>
              );
            })}
          </SelectGroup>
        ))}
      </SelectContent>
    </Select>
  );
}
