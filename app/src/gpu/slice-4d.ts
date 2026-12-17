export interface SimplicialBoundary4D {
  vertices4D: Float64Array;
  edges: Uint16Array;
  triangles: Uint16Array;
  tetrahedra: Uint16Array;
}

export interface SliceCounts {
  vertices: number;
  edges: number;
  faces: number;
  euler: number;
}

export interface SliceGeometry3D {
  vertices: Float32Array;
  edges: Uint32Array;
  triangles: Uint32Array;
  surfaceVertices: Float32Array;
  edgePositions: Float32Array;
  counts: SliceCounts;
}

const EDGE_VERTICES = [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]] as const;
const FACE_VERTICES = [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]] as const;

function simplexKey(values: readonly number[]): string {
  return [...values].sort((left, right) => left - right).join(',');
}

function edgeKey(left: number, right: number, vertexCount: number): number {
  const low = Math.min(left, right);
  const high = Math.max(left, right);
  return low * vertexCount + high;
}

function dot4(left: readonly number[], right: readonly number[]): number {
  return left[0] * right[0] + left[1] * right[1] + left[2] * right[2] + left[3] * right[3];
}

function cross3(left: readonly number[], right: readonly number[]): [number, number, number] {
  return [
    left[1] * right[2] - left[2] * right[1],
    left[2] * right[0] - left[0] * right[2],
    left[0] * right[1] - left[1] * right[0],
  ];
}

function subtract3(left: readonly number[], right: readonly number[]): [number, number, number] {
  return [left[0] - right[0], left[1] - right[1], left[2] - right[2]];
}

function normalize3(value: readonly number[]): [number, number, number] | null {
  const length = Math.hypot(value[0], value[1], value[2]);
  return length > 1e-12 ? [value[0] / length, value[1] / length, value[2] / length] : null;
}

function validateRotation(rotation: Float64Array): void {
  if (rotation.length !== 16 || !Array.from(rotation).every(Number.isFinite)) {
    throw new RangeError('A 4D slice rotation must contain 16 finite matrix values.');
  }
}

export function createSimplicialSlicer(boundary: SimplicialBoundary4D) {
  if (boundary.vertices4D.length === 0 || boundary.vertices4D.length % 4 !== 0 ||
      boundary.edges.length % 2 !== 0 || boundary.triangles.length % 3 !== 0 ||
      boundary.tetrahedra.length % 4 !== 0 ||
      !Array.from(boundary.vertices4D).every(Number.isFinite)) {
    throw new RangeError('A simplicial 4D boundary must contain finite vertices and complete simplices.');
  }
  const vertexCount = boundary.vertices4D.length / 4;
  const edgeSet = new Set<number>();
  const triangleSet = new Set<string>();
  for (let offset = 0; offset < boundary.edges.length; offset += 2) {
    const left = boundary.edges[offset];
    const right = boundary.edges[offset + 1];
    if (left >= vertexCount || right >= vertexCount || left === right) {
      throw new RangeError('A simplicial boundary edge references an invalid vertex.');
    }
    const key = edgeKey(left, right, vertexCount);
    if (edgeSet.has(key)) throw new RangeError('A simplicial boundary contains a duplicate edge.');
    edgeSet.add(key);
  }
  for (let offset = 0; offset < boundary.triangles.length; offset += 3) {
    const face = [
      boundary.triangles[offset],
      boundary.triangles[offset + 1],
      boundary.triangles[offset + 2],
    ];
    if (face.some((vertex) => vertex >= vertexCount) || new Set(face).size !== 3 ||
        !edgeSet.has(edgeKey(face[0], face[1], vertexCount)) ||
        !edgeSet.has(edgeKey(face[0], face[2], vertexCount)) ||
        !edgeSet.has(edgeKey(face[1], face[2], vertexCount))) {
      throw new RangeError('A simplicial boundary triangle references a missing edge or vertex.');
    }
    const key = simplexKey(face);
    if (triangleSet.has(key)) throw new RangeError('A simplicial boundary contains a duplicate triangle.');
    triangleSet.add(key);
  }
  const cells: number[][] = [];
  for (let offset = 0; offset < boundary.tetrahedra.length; offset += 4) {
    const cell = [
      boundary.tetrahedra[offset],
      boundary.tetrahedra[offset + 1],
      boundary.tetrahedra[offset + 2],
      boundary.tetrahedra[offset + 3],
    ];
    if (cell.some((vertex) => vertex >= vertexCount) || new Set(cell).size !== 4 ||
        EDGE_VERTICES.some(([left, right]) =>
          !edgeSet.has(edgeKey(cell[left], cell[right], vertexCount))) ||
        FACE_VERTICES.some((face) => !triangleSet.has(simplexKey(face.map((index) => cell[index]))))) {
      throw new RangeError('A simplicial boundary tetrahedron references a missing simplex.');
    }
    cells.push(cell);
  }

  return function slice(
    rotation: Float64Array,
    offset = 0,
    exactSigns?: Int8Array,
  ): SliceGeometry3D {
    validateRotation(rotation);
    if (!Number.isFinite(offset) ||
        (exactSigns && (exactSigns.length !== vertexCount ||
          Array.from(exactSigns).some((sign) => ![-1, 0, 1].includes(sign))))) {
      throw new RangeError('Slice offset or exact vertex signs are invalid.');
    }

    const transformed = new Array<[number, number, number, number]>(vertexCount);
    const distances = new Float64Array(vertexCount);
    let coordinateScale = 0;
    for (let index = 0; index < boundary.vertices4D.length; index++) {
      coordinateScale = Math.max(coordinateScale, Math.abs(boundary.vertices4D[index]));
    }
    const tolerance = Math.max(1e-12, coordinateScale * 1e-10);
    for (let vertex = 0; vertex < vertexCount; vertex++) {
      const source = Array.from(boundary.vertices4D.subarray(vertex * 4, vertex * 4 + 4));
      const point = [0, 1, 2, 3].map((column) =>
        rotation[column * 4] * source[0] +
        rotation[column * 4 + 1] * source[1] +
        rotation[column * 4 + 2] * source[2] +
        rotation[column * 4 + 3] * source[3],
      ) as [number, number, number, number];
      transformed[vertex] = point;
      let distance = point[3] - offset;
      if (exactSigns) {
        const sign = exactSigns[vertex];
        distance = sign === 0
          ? 0
          : Math.abs(distance) <= tolerance ? sign * tolerance : distance;
        if (sign !== 0 && Math.sign(distance) !== sign) distance = sign * Math.abs(distance);
      } else if (Math.abs(distance) <= tolerance) {
        distance = 0;
      }
      distances[vertex] = distance;
    }

    const vertices: number[][] = [];
    const vertexOnPlane = new Int32Array(vertexCount).fill(-1);
    const edgeOnPlane = new Map<number, number>();
    const registerVertex = (key: number, point: readonly number[]): number => {
      const index = vertices.length;
      vertices.push([point[0], point[1], point[2]]);
      if (key >= 0) vertexOnPlane[key] = index;
      else edgeOnPlane.set(-key - 1, index);
      return index;
    };
    for (let vertex = 0; vertex < vertexCount; vertex++) {
      if (distances[vertex] === 0) registerVertex(vertex, transformed[vertex]);
    }
    for (let offset = 0; offset < boundary.edges.length; offset += 2) {
      const left = boundary.edges[offset];
      const right = boundary.edges[offset + 1];
      const leftDistance = distances[left];
      const rightDistance = distances[right];
      if (leftDistance * rightDistance >= 0) continue;
      const amount = leftDistance / (leftDistance - rightDistance);
      const point = transformed[left].map((value, coordinate) =>
        value + (transformed[right][coordinate] - value) * amount,
      );
      registerVertex(-edgeKey(left, right, vertexCount) - 1, point);
    }

    const center = [0, 1, 2].map((coordinate) =>
      vertices.reduce((sum, point) => sum + point[coordinate], 0) / Math.max(1, vertices.length));
    const faces: number[][] = [];
    const faceKeys = new Set<string>();
    const edges = new Map<number, [number, number]>();
    const triangles: number[] = [];
    const surfaceVertices: number[] = [];
    for (const cell of cells) {
      const polygonIds = new Set<number>();
      for (const vertex of cell) {
        const index = vertexOnPlane[vertex];
        if (index >= 0) polygonIds.add(index);
      }
      for (const [left, right] of EDGE_VERTICES) {
        const index = edgeOnPlane.get(edgeKey(cell[left], cell[right], vertexCount));
        if (index !== undefined) polygonIds.add(index);
      }
      if (polygonIds.size < 3) continue;
      const polygon = Array.from(polygonIds);
      const polygonCenter = [0, 1, 2].map((coordinate) =>
        polygon.reduce((sum, index) => sum + vertices[index][coordinate], 0) / polygon.length);
      const firstAxis = normalize3(subtract3(vertices[polygon[0]], polygonCenter));
      if (!firstAxis) continue;
      let normal: [number, number, number] | null = null;
      for (let index = 1; index < polygon.length - 1 && !normal; index++) {
        normal = normalize3(cross3(
          subtract3(vertices[polygon[index]], vertices[polygon[0]]),
          subtract3(vertices[polygon[index + 1]], vertices[polygon[0]]),
        ));
      }
      if (!normal) continue;
      const secondAxis = cross3(normal, firstAxis);
      polygon.sort((left, right) => {
        const leftDelta = subtract3(vertices[left], polygonCenter);
        const rightDelta = subtract3(vertices[right], polygonCenter);
        const leftAngle = Math.atan2(dot3(leftDelta, secondAxis), dot3(leftDelta, firstAxis));
        const rightAngle = Math.atan2(dot3(rightDelta, secondAxis), dot3(rightDelta, firstAxis));
        return leftAngle - rightAngle;
      });
      const faceCenter = [0, 1, 2].map((coordinate) =>
        polygon.reduce((sum, index) => sum + vertices[index][coordinate], 0) / polygon.length);
      if (dot3(normal, subtract3(faceCenter, center)) < 0) {
        polygon.reverse();
        normal = normal.map((value) => -value) as [number, number, number];
      }
      const faceKey = simplexKey(polygon);
      if (faceKeys.has(faceKey)) continue;
      faceKeys.add(faceKey);
      faces.push(polygon);
      for (let index = 0; index < polygon.length; index++) {
        const left = polygon[index];
        const right = polygon[(index + 1) % polygon.length];
        const key = edgeKey(left, right, vertices.length);
        edges.set(key, [Math.min(left, right), Math.max(left, right)]);
      }
      for (let index = 1; index < polygon.length - 1; index++) {
        const triangle = [polygon[0], polygon[index], polygon[index + 1]];
        triangles.push(...triangle);
        for (const vertex of triangle) {
          surfaceVertices.push(...vertices[vertex], ...normal);
        }
      }
    }

    const edgePairs = Array.from(edges.values());
    const edgePositions = edgePairs.flatMap(([left, right]) => [...vertices[left], ...vertices[right]]);
    return {
      vertices: Float32Array.from(vertices.flat()),
      edges: Uint32Array.from(edgePairs.flat()),
      triangles: Uint32Array.from(triangles),
      surfaceVertices: Float32Array.from(surfaceVertices),
      edgePositions: Float32Array.from(edgePositions),
      counts: {
        vertices: vertices.length,
        edges: edgePairs.length,
        faces: faces.length,
        euler: vertices.length - edgePairs.length + faces.length,
      },
    };
  };
}

function dot3(left: readonly number[], right: readonly number[]): number {
  return left[0] * right[0] + left[1] * right[1] + left[2] * right[2];
}
