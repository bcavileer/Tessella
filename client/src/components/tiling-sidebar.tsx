import { TilingType } from "@/types/tiling";
import { useRef, useState } from "react";
import { Button } from "@/components/ui/button";
import {
  Accordion,
  AccordionContent,
  AccordionItem,
  AccordionTrigger,
} from "@/components/ui/accordion";
import { cn } from "@/lib/utils";
import {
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
import { TILING_REGISTRY, TilingEntry } from "@/lib/tilings";

// Map tiling types to their icon components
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

interface TilingSidebarProps {
  currentTiling: TilingType;
  onTilingSelect: (tiling: TilingType) => void;
}

export function TilingSidebar({
  currentTiling,
  onTilingSelect,
}: TilingSidebarProps) {
  const [open, setOpen] = useState("");
  const triggerRef = useRef<HTMLButtonElement>(null);
  const regularTilings = TILING_REGISTRY.filter((t) => t.category === "Regular");
  const semiRegularTilings = TILING_REGISTRY.filter(
    (t) => t.category === "Semi-Regular",
  );
  const nonPeriodicTilings = TILING_REGISTRY.filter(
    (t) => t.category === "Non-Periodic",
  );

  const renderTilingButton = (tiling: TilingEntry) => {
    const IconComponent = TILING_ICONS[tiling.id] || Grid3X3;
    const isSelected = currentTiling === tiling.id;

    return (
      <Button
        key={tiling.id}
        variant="ghost"
        className={cn(
          "group w-full p-2 h-auto justify-start rounded-md border transition-all duration-200",
          isSelected
            ? "border-primary bg-accent text-primary"
            : "border-border hover:border-primary hover:bg-accent",
        )}
        onClick={() => {
          onTilingSelect(tiling.id);
          setOpen("");
          triggerRef.current?.focus();
        }}
      >
        <div className="flex items-center space-x-2 w-full">
          <div
            className={cn(
              "w-8 h-8 rounded-md flex items-center justify-center flex-shrink-0 transition-colors",
              isSelected
                ? "bg-accent"
                : "bg-muted group-hover:bg-accent",
            )}
          >
            <IconComponent
              className={cn(
                "h-4 w-4 transition-colors",
                isSelected
                  ? "text-primary"
                  : "text-muted-foreground group-hover:text-primary",
              )}
            />
          </div>
          <div className="flex-1 text-left min-w-0">
            <div className="font-medium text-xs truncate">{tiling.name}</div>
            <div className="text-xs text-muted-foreground">{tiling.notation}</div>
          </div>
        </div>
      </Button>
    );
  };

  return (
    <div className="px-3 pt-3 pb-1">
      <Accordion
        type="single"
        collapsible
        value={open}
        onValueChange={setOpen}
        className="w-full"
      >
        <AccordionItem
          value="tiling-patterns"
          className="border border-primary rounded-lg overflow-hidden"
        >
          <AccordionTrigger
            ref={triggerRef}
            className="px-3 py-3 bg-accent text-accent-foreground rounded-t-lg data-[state=closed]:rounded-b-lg hover:bg-accent hover:no-underline focus-visible:outline focus-visible:outline-2 focus-visible:outline-offset-2 focus-visible:outline-ring"
          >
            <span className="flex flex-col items-start text-left">
              <span className="font-mono text-[10px] uppercase tracking-[0.12em] text-accent-foreground">Pattern:</span>
              <span className="mt-1 font-display text-lg leading-tight">
                {TILING_REGISTRY.find((tiling) => tiling.id === currentTiling)?.name}
              </span>
            </span>
          </AccordionTrigger>
          <AccordionContent className="px-3 pb-3 pt-3">
            <div className="space-y-4">
              {/* Regular Tilings Section */}
              <div>
                <h3 className="font-mono text-[10px] uppercase tracking-wider text-muted-foreground mb-2">
                  Regular Tilings
                </h3>
                <div className="space-y-1">
                  {regularTilings.map(renderTilingButton)}
                </div>
              </div>

              {/* Semi-regular Tilings Section */}
              <div>
                <h3 className="font-mono text-[10px] uppercase tracking-wider text-muted-foreground mb-2">
                  Semi-Regular Tilings
                </h3>
                <div className="space-y-1">
                  {semiRegularTilings.map(renderTilingButton)}
                </div>
              </div>

              {/* Non-periodic Tilings Section */}
              <div>
                <h3 className="font-mono text-[10px] uppercase tracking-wider text-muted-foreground mb-2">
                  Non-Periodic Tilings
                </h3>
                <div className="space-y-1">
                  {nonPeriodicTilings.map(renderTilingButton)}
                </div>
              </div>
            </div>
          </AccordionContent>
        </AccordionItem>
      </Accordion>
    </div>
  );
}

