struct FrameUniforms {
  viewProjection: mat4x4<f32>,
  viewport: vec2<f32>,
  timeSeconds: f32,
  flags: u32,
};

@group(0) @binding(0) var<uniform> frame: FrameUniforms;
