import { expect, type Locator, type Page } from '@playwright/test';

function escapeRegExp(value: string): string {
  return value.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
}

export class ExplorerPage {
  readonly page: Page;
  readonly patternPicker: Locator;
  readonly canvas: Locator;

  constructor(page: Page) {
    this.page = page;
    this.patternPicker = page.getByRole('combobox', { name: /^Pattern:/ });
    this.canvas = page.locator('canvas[data-active-renderer="true"]');
  }

  async goto(search = ''): Promise<void> {
    await this.page.goto(`/book-1/explore${search}`);
    await expect(this.canvas).toBeVisible();
  }

  async selectPattern(name: string): Promise<void> {
    await this.patternPicker.click();
    await this.page.getByRole('option', {
      name: new RegExp(`^${escapeRegExp(name)}`),
    }).click();
    await expect(this.patternPicker).toHaveAccessibleName(`Pattern: ${name}`);
  }

  async selectPenroseType(type: 'P1' | 'P2' | 'P3'): Promise<void> {
    const variant = this.page.getByRole('combobox', { name: 'Penrose Type' });
    await variant.click();
    await this.page.getByRole('option', { name: new RegExp(`^${type}\\b`) }).click();
    await expect(variant).toContainText(type);
  }

  async canvasCoverage(): Promise<number> {
    return this.canvas.evaluate(async (element) => {
      const canvas = element as HTMLCanvasElement;
      if (canvas.width === 0 || canvas.height === 0) return 0;
      const image = new Image();
      image.src = canvas.toDataURL();
      await image.decode();
      const sampleCanvas = document.createElement('canvas');
      sampleCanvas.width = canvas.width;
      sampleCanvas.height = canvas.height;
      const context = sampleCanvas.getContext('2d');
      if (!context) return 0;
      context.drawImage(image, 0, 0);
      const { data } = context.getImageData(0, 0, canvas.width, canvas.height);
      let total = 0;
      let ink = 0;
      for (let index = 0; index < data.length; index += 4 * 97) {
        total++;
        const red = data[index];
        const green = data[index + 1];
        const blue = data[index + 2];
        const alpha = data[index + 3];
        if (alpha > 0 && !(red > 240 && green > 240 && blue > 240)) ink++;
      }
      return total === 0 ? 0 : ink / total;
    });
  }

  async canvasColorVariation(): Promise<number> {
    return this.canvas.evaluate(async (element) => {
      const canvas = element as HTMLCanvasElement;
      if (canvas.width === 0 || canvas.height === 0) return 0;
      const image = new Image();
      image.src = canvas.toDataURL();
      await image.decode();
      const sampleCanvas = document.createElement('canvas');
      sampleCanvas.width = canvas.width;
      sampleCanvas.height = canvas.height;
      const context = sampleCanvas.getContext('2d');
      if (!context) return 0;
      context.drawImage(image, 0, 0);
      const { data } = context.getImageData(0, 0, canvas.width, canvas.height);
      const colors = new Map<number, number>();
      let total = 0;
      let dominant = 0;
      for (let y = 0; y < canvas.height; y += 8) {
        for (let x = 0; x < canvas.width; x += 8) {
          const index = (y * canvas.width + x) * 4;
          if (data[index + 3] < 200) continue;
          const color = ((data[index] >> 4) << 8) |
            ((data[index + 1] >> 4) << 4) |
            (data[index + 2] >> 4);
          const count = (colors.get(color) ?? 0) + 1;
          colors.set(color, count);
          total++;
          dominant = Math.max(dominant, count);
        }
      }
      return total === 0 ? 0 : (total - dominant) / total;
    });
  }

  async canvasDataUrl(): Promise<string> {
    return this.canvas.evaluate((element) => (element as HTMLCanvasElement).toDataURL());
  }

  async compareZoomOverlap(beforeDataUrl: string, zoomRatio: number): Promise<number> {
    return this.canvas.evaluate(async (element, input) => {
      const current = element as HTMLCanvasElement;
      const image = new Image();
      image.src = input.beforeDataUrl;
      await image.decode();
      if (image.width !== current.width || image.height !== current.height || input.zoomRatio <= 0) return 0;

      const reference = document.createElement('canvas');
      reference.width = image.width;
      reference.height = image.height;
      const context = reference.getContext('2d');
      if (!context) return 0;
      const centerX = current.width / 2;
      const centerY = current.height / 2;
      context.translate(centerX, centerY);
      context.scale(input.zoomRatio, input.zoomRatio);
      context.translate(-centerX, -centerY);
      context.drawImage(image, 0, 0);
      const before = context.getImageData(0, 0, current.width, current.height).data;
      const currentImage = new Image();
      currentImage.src = current.toDataURL();
      await currentImage.decode();
      const afterCanvas = document.createElement('canvas');
      afterCanvas.width = current.width;
      afterCanvas.height = current.height;
      const afterContext = afterCanvas.getContext('2d');
      if (!afterContext) return 0;
      afterContext.drawImage(currentImage, 0, 0);
      const after = afterContext.getImageData(0, 0, current.width, current.height).data;
      let matches = 0;
      let samples = 0;

      for (let y = 16; y < current.height - 16; y += 19) {
        for (let x = 16; x < current.width - 16; x += 19) {
          const index = (y * current.width + x) * 4;
          if ([0, 1, 2].every((offset) =>
            Math.abs(before[index + offset] - after[index + offset]) <= 8
          )) matches++;
          samples++;
        }
      }
      return samples === 0 ? 0 : matches / samples;
    }, { beforeDataUrl, zoomRatio });
  }
}
