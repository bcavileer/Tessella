fn lineCoverage(signedDistance: f32, halfWidth: f32) -> f32 {
  let feather = max(fwidth(signedDistance), 0.00001);
  return 1.0 - smoothstep(halfWidth - feather, halfWidth + feather, abs(signedDistance));
}

fn filledEdgeCoverage(signedDistance: f32) -> f32 {
  let feather = max(fwidth(signedDistance), 0.00001);
  return 1.0 - smoothstep(-feather, feather, signedDistance);
}
