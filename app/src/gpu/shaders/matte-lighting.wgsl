fn matteDiffuse(normal: vec3<f32>, lightDirection: vec3<f32>, ambient: f32, keyStrength: f32) -> f32 {
  return ambient + keyStrength * max(dot(normalize(normal), normalize(lightDirection)), 0.0);
}

fn broadRim(normal: vec3<f32>, viewDirection: vec3<f32>, strength: f32) -> f32 {
  let edge = 1.0 - max(dot(normalize(normal), normalize(viewDirection)), 0.0);
  return strength * edge * edge * edge;
}

fn neutralToneMap(linearColor: vec3<f32>) -> vec3<f32> {
  return linearColor / (vec3<f32>(1.0) + linearColor);
}
