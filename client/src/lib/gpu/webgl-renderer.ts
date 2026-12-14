import { performanceCapture } from '../performance-capture';
import { packedSceneBytes, drawRanges, gpuUniforms, visibleDrawRuns } from './gpu-packing';
import { hexRgb } from './gpu-color';
import { EDGE_BYTES, EDGE_QUAD_VERTICES, VERTEX_BYTES } from './gpu-layout';
import type { GpuEnvironment, GpuRenderer, PackedScene } from './gpu-types';

const GLSL_UNIFORMS = `
uniform vec4 view;
uniform vec4 camera;
uniform vec4 transformData;
uniform vec4 modes;
uniform vec4 gridColor;
vec4 clipPosition(vec2 worldPosition) {
  vec2 local = (worldPosition + camera.xy - view.xy * 0.5) * transformData.z;
  vec2 rotated = vec2(
    local.x * transformData.x - local.y * transformData.y,
    local.x * transformData.y + local.y * transformData.x
  );
  vec2 screen = rotated + view.xy * 0.5;
  return vec4(screen.x / view.x * 2.0 - 1.0, 1.0 - screen.y / view.y * 2.0, 0.0, 1.0);
}
`;

const WEBGL_VERTEX = `#version 300 es
layout(location=0) in vec2 position;
layout(location=1) in vec3 hsl;
layout(location=2) in float colorOffset;
${GLSL_UNIFORMS}
out vec3 tileHsl;
out float tileOffset;
void main() {
  gl_Position = clipPosition(position);
  tileHsl = hsl;
  tileOffset = colorOffset;
}`;

// Corners reproduce the former per-vertex quad: (a,+) (b,+) (b,-) (a,+) (b,-) (a,-).
const WEBGL_LINE_VERTEX = `#version 300 es
layout(location=0) in vec4 edge;
${GLSL_UNIFORMS}
out float lineSide;
void main() {
  int corner = gl_VertexID;
  bool useEnd = corner == 1 || corner == 2 || corner == 4;
  float side = (corner == 0 || corner == 1 || corner == 3) ? 1.0 : -1.0;
  vec2 delta = edge.zw - edge.xy;
  float edgeLength = length(delta);
  vec2 normal = edgeLength > 0.0 ? vec2(-delta.y, delta.x) / edgeLength : vec2(0.0);
  vec2 worldPosition = (useEnd ? edge.zw : edge.xy)
    + normal * side * ((modes.z * 0.5 + 1.0 / view.z) / transformData.z);
  gl_Position = clipPosition(worldPosition);
  lineSide = side;
}`;

const COLOR_FUNCTION_GLSL = `
vec3 hslToRgb(vec3 hsl) {
  float h = fract(hsl.x);
  float saturation = hsl.y;
  float lightness = hsl.z;
  float chroma = (1.0 - abs(2.0 * lightness - 1.0)) * saturation;
  float x = chroma * (1.0 - abs(mod(h * 6.0, 2.0) - 1.0));
  vec3 rgb;
  if (h * 6.0 < 1.0) rgb = vec3(chroma, x, 0.0);
  else if (h * 6.0 < 2.0) rgb = vec3(x, chroma, 0.0);
  else if (h * 6.0 < 3.0) rgb = vec3(0.0, chroma, x);
  else if (h * 6.0 < 4.0) rgb = vec3(0.0, x, chroma);
  else if (h * 6.0 < 5.0) rgb = vec3(x, 0.0, chroma);
  else rgb = vec3(chroma, 0.0, x);
  return rgb + vec3(lightness - chroma * 0.5);
}
`;

const WEBGL_FRAGMENT = `#version 300 es
precision highp float;
in vec3 tileHsl;
in float tileOffset;
uniform vec4 transformData;
uniform vec4 modes;
out vec4 outputColor;
${COLOR_FUNCTION_GLSL}
void main() {
  float hue = tileHsl.x;
  if (modes.x > 0.5) {
    hue = fract(hue + transformData.w + (modes.x > 1.5 ? tileOffset : 0.0));
  }
  float lightness = tileHsl.z;
  if (modes.x > 0.5 && tileHsl.y == 0.0) {
    lightness = clamp(lightness + 0.2 * sin(hue * 6.283185307), 0.0, 1.0);
  }
  outputColor = vec4(hslToRgb(vec3(hue, tileHsl.y, lightness)), 1.0);
}`;

const WEBGL_LINE_FRAGMENT = `#version 300 es
precision highp float;
in float lineSide;
uniform vec4 modes;
uniform vec4 view;
uniform vec4 gridColor;
out vec4 outputColor;
${COLOR_FUNCTION_GLSL}
void main() {
  float lineDistance = lineSide * (modes.z * 0.5 + 1.0 / view.z);
  float pixelWidth = max(fwidth(lineDistance), 0.00001);
  float coverage = clamp((modes.z * 0.5 - lineDistance) / pixelWidth + 0.5, 0.0, 1.0)
    - clamp((-modes.z * 0.5 - lineDistance) / pixelWidth + 0.5, 0.0, 1.0);
  // Each shared edge is drawn once; match the coverage of the two overlapping strokes Canvas draws.
  outputColor = vec4(hslToRgb(gridColor.xyz), coverage * (2.0 - coverage));
}`;

function compileShader(gl: WebGL2RenderingContext, type: number, source: string): WebGLShader {
  const shader = gl.createShader(type);
  if (!shader) throw new Error('Unable to allocate a WebGL shader.');
  gl.shaderSource(shader, source);
  gl.compileShader(shader);
  if (!gl.getShaderParameter(shader, gl.COMPILE_STATUS)) {
    const message = gl.getShaderInfoLog(shader) ?? 'Unknown shader compilation error';
    gl.deleteShader(shader);
    throw new Error(message);
  }
  return shader;
}

function linkProgram(gl: WebGL2RenderingContext, vertexSource: string, fragmentSource: string): WebGLProgram {
  const vertexShader = compileShader(gl, gl.VERTEX_SHADER, vertexSource);
  const fragmentShader = compileShader(gl, gl.FRAGMENT_SHADER, fragmentSource);
  const program = gl.createProgram();
  if (!program) throw new Error('Unable to allocate a WebGL program.');
  gl.attachShader(program, vertexShader);
  gl.attachShader(program, fragmentShader);
  gl.linkProgram(program);
  gl.deleteShader(vertexShader);
  gl.deleteShader(fragmentShader);
  if (!gl.getProgramParameter(program, gl.LINK_STATUS)) {
    const message = gl.getProgramInfoLog(program) ?? 'Unknown WebGL link error';
    gl.deleteProgram(program);
    throw new Error(message);
  }
  return program;
}

type UniformLocations = (WebGLUniformLocation | null)[];

const UNIFORM_NAMES = ['view', 'camera', 'transformData', 'modes', 'gridColor'];

function uniformLocationsFor(gl: WebGL2RenderingContext, program: WebGLProgram): UniformLocations {
  return UNIFORM_NAMES.map((name) => gl.getUniformLocation(program, name));
}

// Unused uniforms resolve to null locations, which WebGL ignores.
function setUniforms(gl: WebGL2RenderingContext, locations: UniformLocations, values: Float32Array): void {
  locations.forEach((location, index) => gl.uniform4fv(location, values.subarray(index * 4, index * 4 + 4)));
}

export function createWebGl2Renderer(
  canvas: HTMLCanvasElement,
  packed: PackedScene,
  width: number,
  height: number,
  environment?: Partial<GpuEnvironment>,
): GpuRenderer & { environment: Partial<GpuEnvironment> } {
  const gl = canvas.getContext('webgl2', { antialias: true, preserveDrawingBuffer: true });
  if (!gl) throw new Error('WebGL2 is unavailable.');
  const debug = gl.getExtension('WEBGL_debug_renderer_info');
  const activeEnvironment: Partial<GpuEnvironment> = {
    ...environment,
    webgl2Renderer: debug
      ? String(gl.getParameter(debug.UNMASKED_RENDERER_WEBGL))
      : String(gl.getParameter(gl.RENDERER)),
    webgl2Vendor: debug
      ? String(gl.getParameter(debug.UNMASKED_VENDOR_WEBGL))
      : String(gl.getParameter(gl.VENDOR)),
  };
  const program = linkProgram(gl, WEBGL_VERTEX, WEBGL_FRAGMENT);
  const lineProgram = linkProgram(gl, WEBGL_LINE_VERTEX, WEBGL_LINE_FRAGMENT);

  const vertexArray = gl.createVertexArray();
  const vertexBuffer = gl.createBuffer();
  const lineVertexArray = gl.createVertexArray();
  const edgeBuffer = gl.createBuffer();
  if (!vertexArray || !vertexBuffer || !lineVertexArray || !edgeBuffer) {
    throw new Error('Unable to allocate WebGL geometry buffers.');
  }
  const upload = (scene: PackedScene, initial: boolean) => {
    const uploadStart = performanceCapture.isRecording() ? performance.now() : null;
    gl.bindBuffer(gl.ARRAY_BUFFER, vertexBuffer);
    gl.bufferData(gl.ARRAY_BUFFER, scene.vertices, gl.STATIC_DRAW);
    gl.bindBuffer(gl.ARRAY_BUFFER, edgeBuffer);
    gl.bufferData(gl.ARRAY_BUFFER, scene.edges, gl.STATIC_DRAW);
    gl.bindBuffer(gl.ARRAY_BUFFER, null);
    if (uploadStart !== null) performanceCapture.event('upload-submission', {
      durationMs: performance.now() - uploadStart,
      detail: { renderer: 'webgl2', bytes: packedSceneBytes(scene), initial },
    }, performance.timeOrigin + uploadStart);
  };
  upload(packed, true);
  gl.bindVertexArray(vertexArray);
  gl.bindBuffer(gl.ARRAY_BUFFER, vertexBuffer);
  gl.enableVertexAttribArray(0);
  gl.vertexAttribPointer(0, 2, gl.FLOAT, false, VERTEX_BYTES, 0);
  gl.enableVertexAttribArray(1);
  gl.vertexAttribPointer(1, 3, gl.FLOAT, false, VERTEX_BYTES, 8);
  gl.enableVertexAttribArray(2);
  gl.vertexAttribPointer(2, 1, gl.FLOAT, false, VERTEX_BYTES, 20);
  gl.bindVertexArray(lineVertexArray);
  gl.bindBuffer(gl.ARRAY_BUFFER, edgeBuffer);
  gl.enableVertexAttribArray(0);
  gl.vertexAttribPointer(0, 4, gl.FLOAT, false, EDGE_BYTES, 0);
  gl.vertexAttribDivisor(0, 1);
  gl.bindVertexArray(null);
  gl.bindBuffer(gl.ARRAY_BUFFER, null);

  const fillUniforms = uniformLocationsFor(gl, program);
  const lineUniforms = uniformLocationsFor(gl, lineProgram);
  gl.viewport(0, 0, canvas.width, canvas.height);
  gl.enable(gl.BLEND);
  gl.blendFuncSeparate(gl.SRC_ALPHA, gl.ONE_MINUS_SRC_ALPHA, gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
  let capturedPixels: Uint8ClampedArray | null = null;
  let geometry = drawRanges(packed);
  let destroyed = false;
  let failureMessage: string | null = null;
  const failureListeners = new Set<(message: string) => void>();
  const handleContextLost = (event: Event) => {
    event.preventDefault();
    failureMessage = 'The WebGL2 context was lost.';
    failureListeners.forEach((listener) => listener(failureMessage!));
  };
  canvas.addEventListener('webglcontextlost', handleContextLost);

  return {
    environment: activeEnvironment,
    draw(options, capture = false) {
      if (destroyed) throw new Error('The WebGL2 renderer has been destroyed.');
      const uniforms = gpuUniforms(options, width, height, Math.min(canvas.width / width, canvas.height / height), geometry.origin);
      gl.viewport(0, 0, canvas.width, canvas.height);
      gl.clearColor(...hexRgb(options.renderStyle.groutColor), 1);
      gl.clear(gl.COLOR_BUFFER_BIT);
      gl.useProgram(program);
      setUniforms(gl, fillUniforms, uniforms);
      const runs = visibleDrawRuns(geometry, options, width, height);
      gl.bindVertexArray(vertexArray);
      for (const run of runs) {
        if (run.vertexCount) gl.drawArrays(gl.TRIANGLES, run.firstVertex, run.vertexCount);
      }
      if (options.renderStyle.gridVisible && geometry.edgeCount) {
        gl.useProgram(lineProgram);
        setUniforms(gl, lineUniforms, uniforms);
        gl.bindVertexArray(lineVertexArray);
        gl.bindBuffer(gl.ARRAY_BUFFER, edgeBuffer);
        // WebGL2 has no base instance, so each run re-points the instanced attribute.
        for (const run of runs) {
          if (!run.edgeCount) continue;
          gl.vertexAttribPointer(0, 4, gl.FLOAT, false, EDGE_BYTES, run.firstEdge * EDGE_BYTES);
          gl.drawArraysInstanced(gl.TRIANGLES, 0, EDGE_QUAD_VERTICES, run.edgeCount);
        }
        gl.bindBuffer(gl.ARRAY_BUFFER, null);
      }
      gl.bindVertexArray(null);
      if (capture) {
        // Read the physical backing store, which differs from the CSS size at fractional scales.
        const width = canvas.width;
        const height = canvas.height;
        const source = new Uint8Array(width * height * 4);
        gl.readPixels(0, 0, width, height, gl.RGBA, gl.UNSIGNED_BYTE, source);
        capturedPixels = new Uint8ClampedArray(source);
        const rowBytes = width * 4;
        for (let y = 0; y < Math.floor(height / 2); y++) {
          const other = height - y - 1;
          for (let x = 0; x < rowBytes; x++) {
            const a = y * rowBytes + x;
            const b = other * rowBytes + x;
            const value = capturedPixels[a];
            capturedPixels[a] = capturedPixels[b];
            capturedPixels[b] = value;
          }
        }
      }
    },
    updateScene(next) {
      if (destroyed) throw new Error('The WebGL2 renderer has been destroyed.');
      upload(next, false);
      geometry = drawRanges(next);
    },
    subscribeFailure(listener) {
      failureListeners.add(listener);
      return () => failureListeners.delete(listener);
    },
    async capture() {
      return capturedPixels;
    },
    async flush() {
      gl.finish();
    },
    destroy() {
      if (destroyed) return;
      destroyed = true;
      canvas.removeEventListener('webglcontextlost', handleContextLost);
      failureListeners.clear();
      gl.deleteBuffer(vertexBuffer);
      gl.deleteBuffer(edgeBuffer);
      gl.deleteVertexArray(vertexArray);
      gl.deleteVertexArray(lineVertexArray);
      gl.deleteProgram(program);
      gl.deleteProgram(lineProgram);
    },
    failure() {
      return failureMessage ?? (gl.isContextLost() ? 'The WebGL2 context was lost.' : null);
    },
  };
}