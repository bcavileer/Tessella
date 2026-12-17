type AttachmentTexture = Pick<GPUTexture, 'width' | 'height' | 'createView' | 'destroy'>;

/** Owns a size-dependent render attachment, such as a depth or MSAA texture. */
export function createRenderAttachment(
  device: { createTexture(descriptor: GPUTextureDescriptor): AttachmentTexture },
  descriptor: Pick<GPUTextureDescriptor, 'format' | 'sampleCount' | 'label'>,
) {
  let current: { texture: AttachmentTexture; view: GPUTextureView } | undefined;
  return {
    viewFor({ width, height }: { readonly width: number; readonly height: number }): GPUTextureView {
      if (current?.texture.width === width && current.texture.height === height) return current.view;
      const texture = device.createTexture({
        ...descriptor,
        size: { width, height },
        usage: GPUTextureUsage.RENDER_ATTACHMENT,
      });
      let view: GPUTextureView;
      try {
        view = texture.createView();
      } catch (error) {
        texture.destroy();
        throw error;
      }
      current?.texture.destroy();
      current = { texture, view };
      return view;
    },
    destroy(): void {
      current?.texture.destroy();
      current = undefined;
    },
  };
}
