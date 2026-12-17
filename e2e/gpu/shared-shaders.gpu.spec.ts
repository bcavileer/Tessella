import { expect, test } from '@playwright/test';

test.describe('shared 3D shader modules', { tag: ['@gpu', '@wgsl'] }, () => {
  test('survives repeated render-target resizes without validation errors', async ({ page }) => {
    await page.goto('/instruments/tiling-workbench?book=periodic');
    const sizes = await page.evaluate(async () => {
      const load = (specifier: string) => import(/* @vite-ignore */ specifier);
      const { createWebGpuCanvasSurface } = await load('/src/gpu/canvas-surface.ts');
      if (!navigator.gpu) throw new Error('WebGPU is unavailable in the GPU test browser.');
      const adapter = await navigator.gpu.requestAdapter();
      if (!adapter) throw new Error('No WebGPU adapter is available in the GPU test browser.');
      const device = await adapter.requestDevice();
      const validationErrors: string[] = [];
      device.onuncapturederror = event => validationErrors.push(event.error.message);
      const canvas = document.createElement('canvas');
      canvas.style.cssText = 'position:fixed;left:0;top:0;width:240px;height:120px';
      document.body.append(canvas);
      let format = navigator.gpu.getPreferredCanvasFormat();
      let texture: GPUTexture | undefined;
      const context = {
        configure(configuration: { format: GPUTextureFormat }) {
          format = configuration.format;
        },
        getCurrentTexture() {
          if (!texture || texture.width !== canvas.width || texture.height !== canvas.height) {
            texture?.destroy();
            texture = device.createTexture({
              size: { width: canvas.width, height: canvas.height },
              format,
              usage: GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC,
            });
          }
          return texture;
        },
        unconfigure() {
          texture?.destroy();
          texture = undefined;
        },
      };
      Object.defineProperty(canvas, 'getContext', { value: () => context });
      const surface = createWebGpuCanvasSurface(canvas, device);
      const first = surface.frame();
      if (!first) throw new Error('Visible WebGPU canvas did not create a frame.');
      const sizes = [first.size];
      const renderAndWait = async (frame: NonNullable<typeof first>) => {
        const encoder = device.createCommandEncoder();
        const pass = encoder.beginRenderPass({
          colorAttachments: [{
            view: frame.colorView,
            clearValue: { r: 0.93, g: 0.92, b: 0.88, a: 1 },
            loadOp: 'clear' as const,
            storeOp: 'store' as const,
          }],
          depthStencilAttachment: {
            view: frame.depthView,
            depthClearValue: 1,
            depthLoadOp: 'clear',
            depthStoreOp: 'store',
          },
        });
        pass.end();
        device.queue.submit([encoder.finish()]);
        const rowBytes = 256;
        const readback = device.createBuffer({
          size: rowBytes,
          usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ,
        });
        const copy = device.createCommandEncoder();
        copy.copyTextureToBuffer(
          { texture: frame.texture },
          { buffer: readback, bytesPerRow: rowBytes, rowsPerImage: 1 },
          { width: 1, height: 1, depthOrArrayLayers: 1 },
        );
        device.queue.submit([copy.finish()]);
        await readback.mapAsync(GPUMapMode.READ);
        const color = Array.from(new Uint8Array(readback.getMappedRange()).slice(0, 4));
        readback.unmap();
        readback.destroy();
        if (color[0] < 100 || color[1] < 100 || color[2] < 100 || color[3] < 200) {
          throw new Error(`Resize render produced a blank pixel: ${color.join(',')}.`);
        }
      };
      await renderAndWait(first);
      for (const height of [150, 180, 130, 200]) {
        canvas.style.height = `${height}px`;
        await new Promise<void>(resolve => requestAnimationFrame(() => requestAnimationFrame(() => resolve())));
        const frame = surface.frame();
        if (!frame) throw new Error(`Visible canvas lost its frame at height ${height}.`);
        sizes.push(frame.size);
        await renderAndWait(frame);
      }
      const cleanupErrors: string[] = [];
      try {
        surface.destroy();
      } catch (error) {
        cleanupErrors.push(`surface: ${error instanceof Error ? error.message : String(error)}`);
      }
      try {
        device.destroy();
      } catch (error) {
        cleanupErrors.push(`device: ${error instanceof Error ? error.message : String(error)}`);
      }
      const expected = [[240, 120], [240, 150], [240, 180], [240, 130], [240, 200]];
      if (sizes.some((size, index) => size.width !== expected[index][0] || size.height !== expected[index][1])) {
        throw new Error(`Unexpected resized frame extents: ${JSON.stringify(sizes)}`);
      }
      if (validationErrors.length) throw new Error(`WebGPU validation errors: ${validationErrors.join('; ')}`);
      if (cleanupErrors.length) throw new Error(`Cleanup errors: ${cleanupErrors.join('; ')}`);
      return true;
    });
    expect(sizes).toBe(true);
  });

  test('keeps coplanar ink edges visible and idle frames pixel-identical', async ({ page }) => {
    await page.goto('/instruments/tiling-workbench?book=periodic');
    const result = await page.evaluate(async () => {
      const load = (specifier: string) => import(/* @vite-ignore */ specifier);
      const { sharedWebGpuDevice } = await load('/src/gpu/device.ts');
      const { createSimplicialRenderer } = await load('/src/gpu/simplicial-renderer.ts');
      const { device } = await sharedWebGpuDevice();
      device.pushErrorScope('validation');

      const canvas = document.createElement('canvas');
      canvas.style.cssText = 'position:fixed;left:-1000px;top:0;width:160px;height:160px';
      document.body.append(canvas);
      let format: GPUTextureFormat = navigator.gpu!.getPreferredCanvasFormat();
      let texture: GPUTexture | undefined;
      const context = {
        configure(configuration: { device: GPUDevice; format: GPUTextureFormat }) {
          format = configuration.format;
        },
        getCurrentTexture() {
          const size = { width: canvas.width, height: canvas.height };
          if (!texture || texture.width !== size.width || texture.height !== size.height) {
            texture?.destroy();
            texture = device.createTexture({
              size,
              format,
              usage: GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC,
            });
          }
          return texture;
        },
        unconfigure() {
          texture?.destroy();
          texture = undefined;
        },
      };
      Object.defineProperty(canvas, 'getContext', { value: () => context });

      const renderer = await createSimplicialRenderer(canvas, () => undefined);
      if (renderer.backend !== 'webgpu') throw new Error('The WebGPU renderer was not selected.');
      const vertex = (x: number, y: number) => [x, y, 0, 0, 0, 1];
      const surfaceVertices = new Float32Array([
        ...vertex(-0.75, -0.75), ...vertex(0.75, -0.75), ...vertex(0.75, 0.75),
        ...vertex(-0.75, -0.75), ...vertex(0.75, 0.75), ...vertex(-0.75, 0.75),
      ]);
      const geometry = {
        surfaceVertices,
        edgePositions: new Float32Array([0, -0.7, 0, 0, 0.7, 0]),
      };
      const identity = new Float32Array([
        1, 0, 0, 0,
        0, 1, 0, 0,
        0, 0, 1, 0,
        0, 0, 0, 1,
      ]);
      const readPixels = async (target: GPUTexture) => {
        const width = target.width;
        const height = target.height;
        const bytesPerRow = Math.ceil(width * 4 / 256) * 256;
        const buffer = device.createBuffer({
          size: bytesPerRow * height,
          usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ,
        });
        const encoder = device.createCommandEncoder();
        encoder.copyTextureToBuffer(
          { texture: target },
          { buffer, bytesPerRow, rowsPerImage: height },
          { width, height, depthOrArrayLayers: 1 },
        );
        device.queue.submit([encoder.finish()]);
        await buffer.mapAsync(GPUMapMode.READ);
        const mapped = new Uint8Array(buffer.getMappedRange());
        const pixels = new Uint8Array(width * height * 4);
        for (let row = 0; row < height; row++) {
          pixels.set(mapped.subarray(row * bytesPerRow, row * bytesPerRow + width * 4), row * width * 4);
        }
        buffer.unmap();
        buffer.destroy();
        return pixels;
      };
      const samePixels = (left: Uint8Array, right: Uint8Array) =>
        left.length === right.length && left.every((value, index) => value === right[index]);

      renderer.draw(geometry, identity);
      if (!texture) throw new Error('The renderer did not request a WebGPU texture.');
      const first = await readPixels(texture);
      await new Promise<void>(resolve => requestAnimationFrame(() => requestAnimationFrame(() => resolve())));
      const idle = await readPixels(texture);
      renderer.draw(geometry, identity);
      const repeated = texture ? await readPixels(texture) : new Uint8Array();
      const width = texture?.width ?? 0;
      const height = texture?.height ?? 0;
      let edgePixels = 0;
      for (let y = Math.floor(height * 0.2); y < Math.floor(height * 0.8); y++) {
        for (let x = Math.floor(width / 2) - 1; x <= Math.floor(width / 2) + 1; x++) {
          const offset = (y * width + x) * 4;
          if (first[offset] < 50 && first[offset + 1] < 60 && first[offset + 2] < 70) edgePixels++;
        }
      }
      const validationError = await device.popErrorScope();
      renderer.destroy();
      canvas.remove();
      return {
        backend: renderer.backend,
        edgePixels,
        idleStable: samePixels(first, idle),
        redrawStable: samePixels(first, repeated),
        validationError: validationError?.message ?? null,
      };
    });
    expect(result.backend).toBe('webgpu');
    expect(result.edgePixels).toBeGreaterThan(20);
    expect(result.idleStable).toBe(true);
    expect(result.redrawStable).toBe(true);
    expect(result.validationError).toBeNull();
  });

  test('compiles shared WGSL with the reflected frame bind group', async ({ page }) => {
    await page.goto('/instruments/tiling-workbench?book=periodic');
    const result = await page.evaluate(async () => {
      const load = (specifier: string) => import(/* @vite-ignore */ specifier);
      const [{ SHARED_WGSL }, { createFrameBindGroupLayout }] = await Promise.all([
        load('/src/gpu/shader-modules.ts'),
        load('/src/gpu/frame-uniforms.ts'),
      ]);
      if (!navigator.gpu) throw new Error('WebGPU is unavailable in the GPU test browser.');
      const adapter = await navigator.gpu.requestAdapter();
      if (!adapter) throw new Error('No WebGPU adapter is available in the GPU test browser.');
      const device = await adapter.requestDevice();
      const code = `${SHARED_WGSL.frameUniforms}
        ${SHARED_WGSL.drafting}
        ${SHARED_WGSL.matteLighting}
        @vertex fn vertexMain(@builtin(vertex_index) index: u32) -> @builtin(position) vec4<f32> {
          let x = f32(i32(index & 1u) * 2 - 1);
          let y = f32(i32((index >> 1u) & 1u) * 2 - 1);
          return frame.viewProjection * vec4<f32>(x, y, 0.0, 1.0);
        }
        @fragment fn fragmentMain() -> @location(0) vec4<f32> {
          let normal = vec3<f32>(0.0, 0.0, 1.0);
          let light = matteDiffuse(normal, vec3<f32>(0.3, 0.5, 1.0), 0.25, 0.7);
          let rim = broadRim(normal, vec3<f32>(0.0, 0.0, 1.0), 0.05);
          let coverage = lineCoverage(0.0, 0.5) * filledEdgeCoverage(-0.5);
          return vec4<f32>(neutralToneMap(vec3<f32>(light + rim)) * coverage, 1.0);
        }`;
      const module = device.createShaderModule({ label: 'shared 3D shaders', code });
      const diagnostics = await module.getCompilationInfo();
      const errors = diagnostics.messages
        .filter((message: GPUCompilationMessage) => message.type === 'error')
        .map((message: GPUCompilationMessage) => `${message.lineNum}:${message.linePos} ${message.message}`);
      if (errors.length) throw new Error(errors.join('\n'));

      const layout = createFrameBindGroupLayout(device);
      const pipelineLayout = device.createPipelineLayout({ bindGroupLayouts: [layout] });
      await device.createRenderPipelineAsync({
        layout: pipelineLayout,
        vertex: { module, entryPoint: 'vertexMain' },
        fragment: {
          module, entryPoint: 'fragmentMain',
          targets: [{ format: navigator.gpu.getPreferredCanvasFormat() }],
        },
        primitive: { topology: 'triangle-list' },
      });
      device.destroy();
      return { errors };
    });
    expect(result.errors).toEqual([]);
  });

  test('compiles matching GLSL helpers in WebGL2', async ({ page }) => {
    await page.goto('/instruments/tiling-workbench?book=periodic');
    const result = await page.evaluate(async () => {
      const load = (specifier: string) => import(/* @vite-ignore */ specifier);
      const { SHARED_GLSL } = await load('/src/gpu/shader-modules.ts');
      const canvas = document.createElement('canvas');
      const gl = canvas.getContext('webgl2');
      if (!gl) throw new Error('WebGL2 is unavailable in the GPU test browser.');

      const compile = (type: number, source: string): WebGLShader => {
        const shader = gl.createShader(type);
        if (!shader) throw new Error('Unable to allocate a WebGL2 shader.');
        gl.shaderSource(shader, source);
        gl.compileShader(shader);
        if (!gl.getShaderParameter(shader, gl.COMPILE_STATUS)) {
          const message = gl.getShaderInfoLog(shader) ?? 'Unknown shader compilation error.';
          gl.deleteShader(shader);
          throw new Error(message);
        }
        return shader;
      };
      const vertex = compile(gl.VERTEX_SHADER, `#version 300 es
        precision highp float;
        void main() { gl_Position = vec4(0.0, 0.0, 0.0, 1.0); }`);
      const fragment = compile(gl.FRAGMENT_SHADER, `#version 300 es
        precision highp float;
        ${SHARED_GLSL.drafting}
        ${SHARED_GLSL.matteLighting}
        out vec4 color;
        void main() {
          float coverage = lineCoverage(0.0, 0.5) * filledEdgeCoverage(-0.5);
          float light = matteDiffuse(vec3(0.0, 0.0, 1.0), vec3(0.3, 0.5, 1.0), 0.25, 0.7);
          float rim = broadRim(vec3(0.0, 0.0, 1.0), vec3(0.0, 0.0, 1.0), 0.05);
          color = vec4(neutralToneMap(vec3(light + rim)) * coverage, 1.0);
        }`);
      const program = gl.createProgram();
      if (!program) throw new Error('Unable to allocate a WebGL2 program.');
      gl.attachShader(program, vertex);
      gl.attachShader(program, fragment);
      gl.linkProgram(program);
      const linked = Boolean(gl.getProgramParameter(program, gl.LINK_STATUS));
      const message = gl.getProgramInfoLog(program);
      gl.deleteProgram(program);
      gl.deleteShader(vertex);
      gl.deleteShader(fragment);
      if (!linked) throw new Error(message || 'WebGL2 shader link failed.');
      return { linked };
    });
    expect(result.linked).toBe(true);
  });
});
