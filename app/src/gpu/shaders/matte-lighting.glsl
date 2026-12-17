float matteDiffuse(vec3 normal, vec3 lightDirection, float ambient, float keyStrength) {
  return ambient + keyStrength * max(dot(normalize(normal), normalize(lightDirection)), 0.0);
}

float broadRim(vec3 normal, vec3 viewDirection, float strength) {
  float edge = 1.0 - max(dot(normalize(normal), normalize(viewDirection)), 0.0);
  return strength * edge * edge * edge;
}

vec3 neutralToneMap(vec3 linearColor) {
  return linearColor / (vec3(1.0) + linearColor);
}
