import { SHARED_GLSL, SHARED_WGSL } from './shader-modules';

export const SECTION_WGSL = `${SHARED_WGSL.frameUniforms}
${SHARED_WGSL.matteLighting}

struct SurfaceInput {
  @location(0) position: vec3f,
  @location(1) normal: vec3f,
};
struct SurfaceOutput {
  @builtin(position) position: vec4f,
  @location(0) normal: vec3f,
  @location(1) point: vec3f,
};
@vertex fn surfaceVertex(input: SurfaceInput) -> SurfaceOutput {
  var output: SurfaceOutput;
  output.position = frame.viewProjection * vec4f(input.position, 1.0);
  output.normal = input.normal;
  output.point = input.position;
  return output;
}
@fragment fn surfaceFragment(input: SurfaceOutput) -> @location(0) vec4f {
  let normal = normalize(input.normal);
  let light = matteDiffuse(normal, vec3f(-0.45, 0.65, 0.8), 0.42, 0.68);
  let fill = matteDiffuse(normal, vec3f(0.45, 0.34, 0.82), 0.0, 0.2);
  let rim = broadRim(normal, normalize(vec3f(0.0, 0.0, 3.0) - input.point), 0.12);
  let color = neutralToneMap(vec3f(0.43, 0.55, 0.61) * (light + fill) + vec3f(rim));
  return vec4f(color, 1.0);
}
struct EdgeInput {
  @location(0) position: vec3f,
};
@vertex fn edgeVertex(input: EdgeInput) -> @builtin(position) vec4f {
  return frame.viewProjection * vec4f(input.position, 1.0);
}
@fragment fn edgeFragment() -> @location(0) vec4f {
  return vec4f(0.055, 0.075, 0.085, 1.0);
}`;

export const SECTION_GLSL = {
  surfaceVertex: `#version 300 es
precision highp float;
layout(location = 0) in vec3 position;
layout(location = 1) in vec3 normal;
uniform mat4 viewProjection;
out vec3 surfaceNormal;
out vec3 surfacePoint;
void main() {
  gl_Position = viewProjection * vec4(position, 1.0);
  surfaceNormal = normal;
  surfacePoint = position;
}`,
  surfaceFragment: `#version 300 es
precision highp float;
${SHARED_GLSL.matteLighting}
in vec3 surfaceNormal;
in vec3 surfacePoint;
out vec4 color;
void main() {
  vec3 normal = normalize(surfaceNormal);
  float light = matteDiffuse(normal, vec3(-0.45, 0.65, 0.8), 0.42, 0.68);
  float fill = matteDiffuse(normal, vec3(0.45, 0.34, 0.82), 0.0, 0.2);
  float rim = broadRim(normal, normalize(vec3(0.0, 0.0, 3.0) - surfacePoint), 0.12);
  color = vec4(neutralToneMap(vec3(0.43, 0.55, 0.61) * (light + fill) + vec3(rim)), 1.0);
}`,
  edgeVertex: `#version 300 es
precision highp float;
layout(location = 0) in vec3 position;
uniform mat4 viewProjection;
void main() {
  gl_Position = viewProjection * vec4(position, 1.0);
}`,
  edgeFragment: `#version 300 es
precision highp float;
out vec4 color;
void main() { color = vec4(0.055, 0.075, 0.085, 1.0); }`,
} as const;
