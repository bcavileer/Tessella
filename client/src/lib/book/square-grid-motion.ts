export const GRID_UNIT = 100;
export const MOTION_LIMIT = 150;

export type GridMove =
  | { kind: 'slide'; x: number; y: number }
  | { kind: 'turn'; x: number; y: number; angle: number }
  | { kind: 'mirror'; x: number; y: number; angle: number };

export type MotionStatus = 'directions' | 'offset' | 'match';

export interface SquareGridMotionResult {
  status: MotionStatus;
  aligned: boolean;
  cornersMatch: boolean;
  matrix: string;
  apply: (px: number, py: number) => { x: number; y: number };
}

const quarterTurns = [[1, 0], [0, 1], [-1, 0], [0, -1]] as const;

function mod(n: number, m: number) {
  return ((n % m) + m) % m;
}

export function normalizeTurnAngle(angle: number) {
  return mod(Math.round(angle), 360);
}

export function normalizeMirrorAngle(angle: number) {
  return mod(Math.round(angle), 180);
}

// Coordinates are hundredths of a tile. Quarter turns and the four D4 mirror
// directions (0°, 45°, 90°, 135°) use exact integer coefficients so the
// coincidence test never depends on trigonometric rounding.
export function squareGridMotion(move: GridMove): SquareGridMotionResult {
  let a = 1, b = 0, c = 0, d = 1, x = 0, y = 0;
  let aligned = true;
  let cornersMatch = false;

  if (move.kind === 'slide') {
    x = move.x;
    y = move.y;
    cornersMatch = mod(x, GRID_UNIT) === 0 && mod(y, GRID_UNIT) === 0;
  } else if (move.kind === 'turn') {
    aligned = mod(move.angle, 90) === 0;
    if (aligned) {
      [a, b] = quarterTurns[mod(move.angle / 90, 4)];
    } else {
      const radians = (move.angle * Math.PI) / 180;
      a = Math.cos(radians);
      b = Math.sin(radians);
    }
    c = -b;
    d = a;
    x = (1 - a) * move.x - c * move.y;
    y = (1 - d) * move.y - b * move.x;
    cornersMatch = aligned && mod(x, GRID_UNIT) === 0 && mod(y, GRID_UNIT) === 0;
  } else {
    const norm = mod(move.angle, 180);
    aligned = mod(norm, 45) === 0;
    if (norm === 0) {
      a = 1; b = 0; c = 0; d = -1;
      x = 0;
      y = 2 * move.y;
    } else if (norm === 45) {
      a = 0; b = 1; c = 1; d = 0;
      x = move.x - move.y;
      y = move.y - move.x;
    } else if (norm === 90) {
      a = -1; b = 0; c = 0; d = 1;
      x = 2 * move.x;
      y = 0;
    } else if (norm === 135) {
      a = 0; b = -1; c = -1; d = 0;
      x = move.x + move.y;
      y = move.x + move.y;
    } else {
      const radians = (norm * Math.PI) / 180;
      const cos2 = Math.cos(2 * radians);
      const sin2 = Math.sin(2 * radians);
      a = cos2; b = sin2; c = sin2; d = -cos2;
      x = move.x - (a * move.x + c * move.y);
      y = move.y - (b * move.x + d * move.y);
    }
    cornersMatch = aligned && mod(x, GRID_UNIT) === 0 && mod(y, GRID_UNIT) === 0;
  }

  const tx = x / GRID_UNIT;
  const ty = y / GRID_UNIT;
  const status: MotionStatus = !aligned ? 'directions' : cornersMatch ? 'match' : 'offset';
  return {
    status,
    aligned,
    cornersMatch,
    matrix: `matrix(${a} ${b} ${c} ${d} ${tx} ${ty})`,
    apply: (px: number, py: number) => ({
      x: a * px + c * py + tx,
      y: b * px + d * py + ty,
    }),
  };
}

function snap(value: number, interval: number, capture: number) {
  const target = Math.round(value / interval) * interval;
  return Math.abs(value - target) <= capture ? target : value;
}

export function clampCoord(value: number) {
  return Math.max(-MOTION_LIMIT, Math.min(MOTION_LIMIT, Math.round(value)));
}

export function snapGridPosition(move: GridMove): GridMove {
  if (move.kind === 'slide') {
    const x = snap(move.x, GRID_UNIT, 9);
    const y = snap(move.y, GRID_UNIT, 9);
    return mod(x, GRID_UNIT) === 0 && mod(y, GRID_UNIT) === 0 ? { ...move, x, y } : move;
  }
  if (move.kind === 'turn') {
    return {
      ...move,
      x: clampCoord(snap(move.x, GRID_UNIT / 2, 9)),
      y: clampCoord(snap(move.y, GRID_UNIT / 2, 9)),
    };
  }
  const norm = mod(move.angle, 180);
  if (norm === 0) {
    return { ...move, y: clampCoord(snap(move.y, GRID_UNIT / 2, 9)) };
  }
  if (norm === 90) {
    return { ...move, x: clampCoord(snap(move.x, GRID_UNIT / 2, 9)) };
  }
  if (norm === 45) {
    const k = move.y - move.x;
    const targetK = snap(k, GRID_UNIT, 12);
    if (targetK === k) return move;
    const dk = targetK - k;
    const dx = Math.trunc(dk / 2);
    const dy = dk - dx;
    return { ...move, x: clampCoord(move.x - dx), y: clampCoord(move.y + dy) };
  }
  if (norm === 135) {
    const s = move.x + move.y;
    const targetS = snap(s, GRID_UNIT, 12);
    if (targetS === s) return move;
    const ds = targetS - s;
    const dx = Math.trunc(ds / 2);
    const dy = ds - dx;
    return { ...move, x: clampCoord(move.x + dx), y: clampCoord(move.y + dy) };
  }
  return move;
}

export function snapGridAngle(angle: number, step = 90, capture = 4) {
  return snap(angle, step, capture);
}

function formatTiles(hundredths: number) {
  const abs = Math.abs(hundredths);
  if (abs % GRID_UNIT === 0) {
    const n = abs / GRID_UNIT;
    return `${n} ${n === 1 ? 'tile' : 'tiles'}`;
  }
  return `${(abs / GRID_UNIT).toFixed(2)} tiles`;
}

export function describeGridMove(move: GridMove): { summary: string; exact: boolean } {
  if (move.kind === 'slide') {
    if (move.x === 0 && move.y === 0) {
      return { summary: 'No shift', exact: true };
    }
    const exact = mod(move.x, 50) === 0 && mod(move.y, 50) === 0;
    const parts: string[] = [];
    if (move.x !== 0) {
      parts.push(`${formatTiles(move.x)} ${move.x > 0 ? 'right' : 'left'}`);
    }
    if (move.y !== 0) {
      parts.push(`${formatTiles(move.y)} ${move.y > 0 ? 'down' : 'up'}`);
    }
    return {
      summary: exact ? parts.join(', ') : `~${parts.join(', ')} (approx.)`,
      exact,
    };
  }

  if (move.kind === 'turn') {
    const xMod = mod(move.x, GRID_UNIT);
    const yMod = mod(move.y, GRID_UNIT);
    let landmark = 'an off-grid point';
    let posExact = false;
    if (xMod === 0 && yMod === 0) {
      landmark = 'a grid corner';
      posExact = true;
    } else if (xMod === 50 && yMod === 50) {
      landmark = 'a tile centre';
      posExact = true;
    } else if ((xMod === 50 && yMod === 0) || (xMod === 0 && yMod === 50)) {
      landmark = 'an edge midpoint';
      posExact = true;
    }
    const angleExact = mod(move.angle, 45) === 0;
    const exact = posExact && angleExact;
    const angleText = angleExact ? `${move.angle}°` : `~${move.angle}°`;
    return {
      summary: `${angleText} about ${landmark}${exact ? '' : ' (approx.)'}`,
      exact,
    };
  }

  const norm = mod(move.angle, 180);
  if (norm === 0) {
    const yMod = mod(move.y, GRID_UNIT);
    if (yMod === 0) return { summary: 'Horizontal mirror on a grid line', exact: true };
    if (yMod === 50) return { summary: 'Horizontal mirror through row centres', exact: true };
    const exact = mod(move.y, 25) === 0;
    return {
      summary: `Horizontal mirror, offset${exact ? '' : ' (approx.)'}`,
      exact,
    };
  }
  if (norm === 90) {
    const xMod = mod(move.x, GRID_UNIT);
    if (xMod === 0) return { summary: 'Vertical mirror on a grid line', exact: true };
    if (xMod === 50) return { summary: 'Vertical mirror through column centres', exact: true };
    const exact = mod(move.x, 25) === 0;
    return {
      summary: `Vertical mirror, offset${exact ? '' : ' (approx.)'}`,
      exact,
    };
  }
  if (norm === 45 || norm === 135) {
    const onGrid = norm === 45
      ? mod(move.y - move.x, GRID_UNIT) === 0
      : mod(move.x + move.y, GRID_UNIT) === 0;
    if (onGrid) {
      return { summary: `Diagonal mirror (${norm}°) through corners`, exact: true };
    }
    return { summary: `Diagonal mirror (${norm}°), offset (approx.)`, exact: false };
  }
  return { summary: `Tilted mirror (~${norm}°, approx.)`, exact: false };
}
