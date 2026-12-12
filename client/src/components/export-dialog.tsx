import { useState } from 'react';
import { Dialog, DialogContent, DialogHeader, DialogTitle, DialogTrigger, DialogDescription } from '@/components/ui/dialog';
import { Button } from '@/components/ui/button';
import { Label } from '@/components/ui/label';
import { Select, SelectContent, SelectItem, SelectTrigger, SelectValue } from '@/components/ui/select';
import { Slider } from '@/components/ui/slider';
import { Input } from '@/components/ui/input';
import { Download, Image, FileImage, Code, Monitor } from 'lucide-react';

interface ExportOptions {
  format: 'png' | 'jpg' | 'svg';
  quality?: number;
  width: number;
  height: number;
  useCurrentCanvas: boolean;
}

interface ExportDialogProps {
  onExport: (options: ExportOptions) => void;
  children: React.ReactNode;
}

// Common export size presets
const SIZE_PRESETS = [
  { name: 'Current Canvas', value: 'current', width: 0, height: 0 },
  { name: '720p (HD)', value: '720p', width: 1280, height: 720 },
  { name: '1080p (Full HD)', value: '1080p', width: 1920, height: 1080 },
  { name: '1440p (2K)', value: '1440p', width: 2560, height: 1440 },
  { name: '4K (Ultra HD)', value: '4k', width: 3840, height: 2160 },
  { name: 'Square 1080x1080', value: 'square', width: 1080, height: 1080 },
  { name: 'Custom Size', value: 'custom', width: 1920, height: 1080 }
];

export function ExportDialog({ onExport, children }: ExportDialogProps) {
  const [isOpen, setIsOpen] = useState(false);
  const [format, setFormat] = useState<'png' | 'jpg' | 'svg'>('png');
  const [quality, setQuality] = useState([0.9]);
  const [sizePreset, setSizePreset] = useState('current');
  const [customWidth, setCustomWidth] = useState(1920);
  const [customHeight, setCustomHeight] = useState(1080);

  const handleExport = () => {
    const currentCanvas = document.querySelector('canvas');
    let width = customWidth;
    let height = customHeight;

    if (sizePreset === 'current' && currentCanvas) {
      width = currentCanvas.width;
      height = currentCanvas.height;
    } else if (sizePreset !== 'custom') {
      const preset = SIZE_PRESETS.find(p => p.value === sizePreset);
      if (preset) {
        width = preset.width;
        height = preset.height;
      }
    }

    onExport({
      format,
      quality: quality[0],
      width,
      height,
      useCurrentCanvas: sizePreset === 'current'
    });
    setIsOpen(false);
  };

  const getFormatIcon = (fmt: string) => {
    switch (fmt) {
      case 'png': return <Image className="h-4 w-4" />;
      case 'jpg': return <FileImage className="h-4 w-4" />;
      case 'svg': return <Code className="h-4 w-4" />;
      default: return <Image className="h-4 w-4" />;
    }
  };

  const getFormatDescription = (fmt: string) => {
    switch (fmt) {
      case 'png': return 'High quality with transparency support';
      case 'jpg': return 'Smaller file size, good for sharing';
      case 'svg': return 'Vector format, scalable for any size';
      default: return '';
    }
  };

  return (
    <Dialog open={isOpen} onOpenChange={setIsOpen}>
      <DialogTrigger asChild>
        {children}
      </DialogTrigger>
      <DialogContent className="export-dialog sm:max-w-md max-h-[90vh] max-h-[90dvh] overflow-y-auto">
        <DialogHeader>
          <DialogTitle className="export-dialog-title flex items-center space-x-2">
            <Download className="h-5 w-5" />
            <span>Export Pattern</span>
          </DialogTitle>
          <DialogDescription>
            Choose export format, quality, and size for your tiling pattern.
          </DialogDescription>
        </DialogHeader>
        
        <div className="export-dialog-content space-y-6 py-4">
          {/* Format Selection */}
          <div className="export-format-section space-y-3">
            <Label className="export-format-label text-sm font-medium">Export Format</Label>
            <Select value={format} onValueChange={(value: 'png' | 'jpg' | 'svg') => setFormat(value)}>
              <SelectTrigger className="export-format-trigger" aria-label="Export Format">
                <SelectValue />
              </SelectTrigger>
              <SelectContent className="export-format-options">
                <SelectItem value="png" className="export-option-png">
                  <div className="flex items-center space-x-2">
                    {getFormatIcon('png')}
                    <div className="flex flex-col">
                      <span className="font-medium">PNG</span>
                      <span className="text-xs text-muted-foreground">High quality with transparency</span>
                    </div>
                  </div>
                </SelectItem>
                <SelectItem value="jpg" className="export-option-jpg">
                  <div className="flex items-center space-x-2">
                    {getFormatIcon('jpg')}
                    <div className="flex flex-col">
                      <span className="font-medium">JPEG</span>
                      <span className="text-xs text-muted-foreground">Smaller file size, good for sharing</span>
                    </div>
                  </div>
                </SelectItem>
                <SelectItem value="svg" className="export-option-svg">
                  <div className="flex items-center space-x-2">
                    {getFormatIcon('svg')}
                    <div className="flex flex-col">
                      <span className="font-medium">SVG</span>
                      <span className="text-xs text-muted-foreground">Vector format, scalable</span>
                    </div>
                  </div>
                </SelectItem>
              </SelectContent>
            </Select>
            <p className="export-format-description text-xs text-muted-foreground">
              {getFormatDescription(format)}
            </p>
          </div>

          {/* Size Selection */}
          <div className="export-size-section space-y-3">
            <Label className="export-size-label text-sm font-medium">Export Size</Label>
            <Select value={sizePreset} onValueChange={setSizePreset}>
              <SelectTrigger className="export-size-trigger" aria-label="Export Size">
                <SelectValue />
              </SelectTrigger>
              <SelectContent className="export-size-options">
                {SIZE_PRESETS.map((preset) => (
                  <SelectItem key={preset.value} value={preset.value} className={`export-option-${preset.value}`}>
                    <div className="flex items-center space-x-2">
                      <Monitor className="h-4 w-4" />
                      <div className="flex flex-col">
                        <span className="font-medium">{preset.name}</span>
                        {preset.value !== 'current' && (
                          <span className="text-xs text-muted-foreground">{preset.width} × {preset.height}</span>
                        )}
                      </div>
                    </div>
                  </SelectItem>
                ))}
              </SelectContent>
            </Select>
            
            {/* Custom Size Inputs */}
            {sizePreset === 'custom' && (
              <div className="export-custom-size flex space-x-2">
                <div className="flex-1">
                  <Label className="text-xs text-muted-foreground">Width</Label>
                  <Input
                    aria-label="Width"
                    type="number"
                    value={customWidth}
                    onChange={(e) => setCustomWidth(parseInt(e.target.value) || 1920)}
                    className="export-width-input"
                    min="100"
                    max="7680"
                  />
                </div>
                <div className="flex-1">
                  <Label className="text-xs text-muted-foreground">Height</Label>
                  <Input
                    aria-label="Height"
                    type="number"
                    value={customHeight}
                    onChange={(e) => setCustomHeight(parseInt(e.target.value) || 1080)}
                    className="export-height-input"
                    min="100"
                    max="4320"
                  />
                </div>
              </div>
            )}
          </div>

          {/* Quality Slider (only for raster formats) */}
          {format !== 'svg' && (
            <div className="export-quality-section space-y-3">
              <div className="flex items-center justify-between">
                <Label className="export-quality-label text-sm font-medium">Quality</Label>
                <span className="export-quality-value text-sm text-muted-foreground">
                  {Math.round(quality[0] * 100)}%
                </span>
              </div>
              <Slider
                value={quality}
                onValueChange={setQuality}
                max={1}
                min={0.1}
                step={0.1}
                className="export-quality-slider"
                thumbShape="triangle"
                aria-label="Quality"
              />
              <p className="export-quality-description text-xs text-muted-foreground">
                Higher quality means larger file size
              </p>
            </div>
          )}

          {/* Export Actions */}
          <div className="export-actions flex space-x-3 pt-4">
            <Button
              variant="outline"
              onClick={() => setIsOpen(false)}
              className="export-cancel-btn flex-1"
            >
              Cancel
            </Button>
            <Button
              onClick={handleExport}
              className="export-download-btn flex-1 bg-primary hover:bg-primary/90"
            >
              <Download className="h-4 w-4 mr-2" />
              Download
            </Button>
          </div>
        </div>
      </DialogContent>
    </Dialog>
  );
}