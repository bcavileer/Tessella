export type JsonRecord = Record<string, unknown>;

export function isRecord(value: unknown): value is JsonRecord {
  return value !== null && typeof value === 'object' && !Array.isArray(value);
}

export function isSafeInteger(value: unknown): value is number {
  return typeof value === 'number' && Number.isSafeInteger(value);
}

export function hasExactKeys(value: JsonRecord, keys: readonly string[]): boolean {
  return Object.keys(value).length === keys.length && keys.every((key) => key in value);
}

export function isFractionRecord(
  value: unknown,
): value is JsonRecord & { numerator: number; denominator: number } {
  return isRecord(value) &&
    isSafeInteger(value.numerator) &&
    isSafeInteger(value.denominator) &&
    value.denominator > 0;
}

export function parseFigureData<T>(
  serialized: string | undefined,
  name: string,
  validate: (value: unknown) => value is T,
): T {
  if (serialized === undefined) {
    throw new Error(`Missing generated ${name} data. Run npm run build:figures.`);
  }

  let value: unknown;
  try {
    value = JSON.parse(serialized);
  } catch (error) {
    if (!(error instanceof SyntaxError)) throw error;
    throw new Error(`Malformed generated ${name} data. Run npm run build:figures.`, { cause: error });
  }
  if (!validate(value)) {
    throw new Error(`Malformed generated ${name} data. Run npm run build:figures.`);
  }
  return value;
}
