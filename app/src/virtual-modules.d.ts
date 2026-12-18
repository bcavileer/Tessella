declare module 'virtual:tessella-katex' {
  export const COMPILED_MATH: Readonly<Record<string, string>>;
}

declare module 'virtual:tessella-proof-data' {
  export const HEADLINE_THEOREMS_DATA: unknown;
  export const LEAN_SOURCE_MODULES_DATA: unknown;
}
