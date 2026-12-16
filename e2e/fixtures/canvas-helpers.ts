import type { Locator, Page } from '@playwright/test';

export async function sampleCanvasInkCoverage(canvas: Locator): Promise<number> {
  return canvas.evaluate(async (element) => {
    const el = element as HTMLCanvasElement;
    if (el.width === 0 || el.height === 0) return 0;
    const image = new Image();
    image.src = el.toDataURL();
    await image.decode();
    const sample = document.createElement('canvas');
    sample.width = el.width;
    sample.height = el.height;
    const context = sample.getContext('2d');
    if (!context) return 0;
    context.drawImage(image, 0, 0);
    const { data } = context.getImageData(0, 0, el.width, el.height);
    let total = 0;
    let ink = 0;
    for (let index = 0; index < data.length; index += 4 * 97) {
      total++;
      const alpha = data[index + 3];
      if (alpha > 0 && !(data[index] > 240 && data[index + 1] > 240 && data[index + 2] > 240)) {
        ink++;
      }
    }
    return total === 0 ? 0 : ink / total;
  });
}

export async function sampleCanvasOpaqueCoverage(canvas: Locator): Promise<number> {
  return canvas.evaluate((element) => {
    const el = element as HTMLCanvasElement;
    const context = el.getContext('2d');
    if (!context) return 0;
    const { data } = context.getImageData(0, 0, el.width, el.height);
    let opaque = 0;
    let total = 0;
    for (let index = 3; index < data.length; index += 4 * 97) {
      total++;
      if (data[index] === 255) opaque++;
    }
    return total === 0 ? 0 : opaque / total;
  });
}

export async function hasCanvasColorVariation(canvas: Locator): Promise<boolean> {
  return canvas.evaluate((element) => {
    const el = element as HTMLCanvasElement;
    const context = el.getContext('2d');
    if (!context) return false;
    const { data } = context.getImageData(0, 0, el.width, el.height);
    const first = Array.from(data.slice(0, 4));
    for (let index = 4 * 97; index < data.length; index += 4 * 97) {
      if (first.some((value, channel) => data[index + channel] !== value)) return true;
    }
    return false;
  });
}

export async function pngMatchesActiveCanvas(page: Page, pngBase64: string): Promise<boolean> {
  return page.evaluate(async (encoded) => {
    const image = new Image();
    image.src = `data:image/png;base64,${encoded}`;
    await image.decode();
    const canvas = document.querySelector('canvas[data-active-renderer="true"]');
    if (
      !(canvas instanceof HTMLCanvasElement) ||
      image.width !== canvas.width ||
      image.height !== canvas.height
    ) {
      return false;
    }

    const readPixels = (source: CanvasImageSource, width: number, height: number) => {
      const sample = document.createElement('canvas');
      sample.width = width;
      sample.height = height;
      const context = sample.getContext('2d');
      if (!context) return null;
      context.drawImage(source, 0, 0);
      return context.getImageData(0, 0, width, height).data;
    };

    const visibleImage = new Image();
    visibleImage.src = canvas.toDataURL();
    await visibleImage.decode();
    const exportedPixels = readPixels(image, image.width, image.height);
    const visiblePixels = readPixels(visibleImage, canvas.width, canvas.height);
    return (
      exportedPixels !== null &&
      visiblePixels !== null &&
      exportedPixels.length === visiblePixels.length &&
      exportedPixels.every((pixel, index) => pixel === visiblePixels[index])
    );
  }, pngBase64);
}

export async function inspectPng(
  page: Page,
  pngBase64: string,
): Promise<{ width: number; height: number; hasVisibleVariation: boolean }> {
  return page.evaluate(async (encoded) => {
    const image = new Image();
    image.src = `data:image/png;base64,${encoded}`;
    await image.decode();
    const sample = document.createElement('canvas');
    sample.width = image.width;
    sample.height = image.height;
    const context = sample.getContext('2d');
    if (!context) throw new Error('Canvas 2D is unavailable for PNG inspection.');
    context.drawImage(image, 0, 0);
    const { data } = context.getImageData(0, 0, image.width, image.height);
    const first = Array.from(data.slice(0, 4));
    let hasVisibleVariation = false;
    for (let index = 4; index < data.length; index += 4) {
      if (first.some((value, channel) => data[index + channel] !== value)) {
        hasVisibleVariation = true;
        break;
      }
    }
    return { width: image.width, height: image.height, hasVisibleVariation };
  }, pngBase64);
}

// Headless Chromium (SwiftShader) cannot present WebGPU swapchain canvases directly;
// provide a stand-in getContext('webgpu') backed by a plain GPUTexture.
export async function installWebGpuStandInContext(page: Page): Promise<void> {
  await page.addInitScript(() => {
    const original = HTMLCanvasElement.prototype.getContext;
    const contexts = new WeakMap<HTMLCanvasElement, unknown>();
    HTMLCanvasElement.prototype.getContext = function (
      this: HTMLCanvasElement,
      kind: string,
      ...args: unknown[]
    ) {
      if (kind !== 'webgpu') {
        return (original as (...a: unknown[]) => unknown).call(this, kind, ...args);
      }
      if (contexts.has(this)) return contexts.get(this);
      const canvas = this;
      const context = {
        device: null as GPUDevice | null,
        format: 'bgra8unorm' as GPUTextureFormat,
        width: 0,
        height: 0,
        texture: null as GPUTexture | null,
        configure({ device, format }: { device: GPUDevice; format: GPUTextureFormat }) {
          this.device = device;
          this.format = format;
        },
        getCurrentTexture() {
          if (!this.texture || this.width !== canvas.width || this.height !== canvas.height) {
            this.texture?.destroy();
            this.width = canvas.width;
            this.height = canvas.height;
            this.texture = this.device!.createTexture({
              size: [this.width, this.height],
              format: this.format,
              usage: GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC,
            });
          }
          return this.texture;
        },
        unconfigure() {
          this.texture?.destroy();
          this.texture = null;
        },
      };
      contexts.set(canvas, context);
      return context;
    } as typeof HTMLCanvasElement.prototype.getContext;
  });
}
