import { expect, type Locator, type Page } from '@playwright/test';
import { sampleCanvasInkCoverage } from '../fixtures/canvas-helpers';

function escapeRegExp(value: string): string {
  return value.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
}

export class WorkbenchPage {
  readonly page: Page;
  readonly patternPicker: Locator;
  readonly canvas: Locator;

  constructor(page: Page) {
    this.page = page;
    this.patternPicker = page.getByRole('combobox', { name: /^Pattern:/ });
    this.canvas = page.locator('canvas[data-active-renderer="true"]');
  }

  async goto(search = ''): Promise<void> {
    const params = new URLSearchParams(search.replace(/^\?/, ''));
    params.set('book', 'periodic');
    await this.page.goto(`/instruments/tiling-workbench?${params}`);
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

  async downloadCurrentCanvas(format: 'PNG' | 'SVG'): Promise<string> {
    await this.page.getByRole('button', { name: 'Export Image', exact: true }).click();
    await this.page.getByRole('combobox', { name: 'Export Format' }).click();
    await this.page.getByRole('option', { name: new RegExp(format) }).click();
    await this.page.getByRole('combobox', { name: 'Export Size' }).click();
    await this.page.getByRole('option', { name: 'Current Canvas' }).click();
    const downloadPromise = this.page.waitForEvent('download');
    await this.page.getByRole('button', { name: 'Download', exact: true }).click();
    const download = await downloadPromise;
    const filePath = await download.path();
    if (!filePath) throw new Error('Playwright did not produce a downloaded file path.');
    return filePath;
  }

  async canvasCoverage(): Promise<number> {
    return sampleCanvasInkCoverage(this.canvas);
  }

  async canvasDataUrl(): Promise<string> {
    return this.canvas.evaluate((element) => (element as HTMLCanvasElement).toDataURL());
  }

  async compareZoomOverlap(beforeDataUrl: string, zoomRatio: number): Promise<number> {
    return this.canvas.evaluate(
      async (element, input) => {
        const current = element as HTMLCanvasElement;
        const image = new Image();
        image.src = input.beforeDataUrl;
        await image.decode();
        if (image.width !== current.width || image.height !== current.height || input.zoomRatio <= 0) {
          return 0;
        }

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
            if (
              [0, 1, 2].every((offset) => Math.abs(before[index + offset] - after[index + offset]) <= 8)
            ) {
              matches++;
            }
            samples++;
          }
        }
        return samples === 0 ? 0 : matches / samples;
      },
      { beforeDataUrl, zoomRatio },
    );
  }
}
