float lineCoverage(float signedDistance, float halfWidth) {
  float feather = max(fwidth(signedDistance), 0.00001);
  return 1.0 - smoothstep(halfWidth - feather, halfWidth + feather, abs(signedDistance));
}

float filledEdgeCoverage(float signedDistance) {
  float feather = max(fwidth(signedDistance), 0.00001);
  return 1.0 - smoothstep(-feather, feather, signedDistance);
}
