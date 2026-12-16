import { PatternParameters, TilingType } from '@/tilings/generate/types';

interface Source {
  label: string;
  url: string;
}

interface Education {
  overview: string;
  detail: string;
  tryThis: string;
  source: Source;
}

const regular: Source = {
  label: 'MathWorld: Regular Tessellation',
  url: 'https://mathworld.wolfram.com/RegularTessellation.html',
};
const semiregular: Source = {
  label: 'MathWorld: Semiregular Tessellation',
  url: 'https://mathworld.wolfram.com/SemiregularTessellation.html',
};
const penrose: Source = {
  label: 'MathWorld: Penrose Tiles',
  url: 'https://mathworld.wolfram.com/PenroseTiles.html',
};
const ammannBeenker: Source = {
  label: 'Tilings Encyclopedia: Ammann–Beenker',
  url: 'https://tilings.math.uni-bielefeld.de/substitution/ammann-beenker/',
};
const truncatedTrihexagonal: Source = {
  label: 'Wikipedia: Truncated trihexagonal tiling',
  url: 'https://en.wikipedia.org/wiki/Truncated_trihexagonal_tiling',
};

const education: Record<TilingType, Education> = {
  square: {
    overview: 'Squares repeat in rows and columns. Four squares meet at each corner.',
    detail: 'The notation 4.4.4.4 counts the sides of each tile around a corner. The square grid is one of the three regular tilings of the plane.',
    tryThis: 'Rotate the view or change the tile spacing to see the grid in a different way.',
    source: regular,
  },
  triangular: {
    overview: 'Triangles can fill the plane by pairing each triangle with a half-turn copy and repeating the pair.',
    detail: 'In the regular version, six equilateral triangles meet at a corner: 3.3.3.3.3.3. The other triangle shapes also tile, but are not regular tessellations.',
    tryThis: 'Choose an isosceles or scalene triangle and look for the repeated pairs.',
    source: regular,
  },
  hexagonal: {
    overview: 'Regular hexagons fit together with three meeting at each corner, as in a honeycomb.',
    detail: 'The notation 6.6.6 means that each of the three tiles around a corner has six sides. This is one of the three regular tilings of the plane.',
    tryThis: 'Switch between pointy-top and flat-top hexagons.',
    source: regular,
  },
  'truncated-square': {
    overview: 'Cutting the corners off a square grid makes octagons, with small squares filling the spaces between them.',
    detail: 'At full truncation the octagons are regular, and a square and two octagons meet at each corner: 4.8.8. At zero truncation the pattern becomes a square grid.',
    tryThis: 'Move the truncation slider from 0% to 100% and watch the corners change.',
    source: semiregular,
  },
  trihexagonal: {
    overview: 'Triangles and hexagons alternate around every corner. This pattern is also called the kagome tiling.',
    detail: 'Its vertex notation is 3.6.3.6: triangle, hexagon, triangle, hexagon. It is a semiregular tiling made from regular polygons.',
    tryThis: 'Follow the alternating triangles and hexagons around a corner.',
    source: semiregular,
  },
  'elongated-triangular': {
    overview: 'Rows of squares are separated by bands of equilateral triangles.',
    detail: 'Three triangles and two squares meet at each vertex, giving the configuration 3.3.3.4.4.',
    tryThis: 'Trace a vertex where two squares meet, then count the three triangles around it.',
    source: semiregular,
  },
  'snub-hexagonal': {
    overview: 'Four triangles and a hexagon meet at each corner in a repeating, handed pattern.',
    detail: 'Its vertex notation is 3.3.3.3.6: four equilateral triangles and one regular hexagon. The two forms are mirror images.',
    tryThis: 'Switch handedness and inspect how the triangle clusters wrap around each hexagon.',
    source: semiregular,
  },
  'truncated-hexagonal': {
    overview: 'Triangles and twelve-sided polygons, called dodecagons, share the plane.',
    detail: 'At each corner one triangle meets two dodecagons, giving the vertex notation 3.12.12. It is a semiregular tiling.',
    tryThis: 'Count the sides of a large tile, then trace the three tiles around one corner.',
    source: semiregular,
  },
  'snub-square': {
    overview: 'Squares and triangles fit together, with the squares tilted alternately left and right.',
    detail: 'The vertex notation 3.3.4.3.4 records three triangles and two squares in order around a corner. A glide reflection carries the pattern onto its mirror image, so it has only one form.',
    tryThis: 'Pick a square and compare its tilt with each square that shares a corner with it.',
    source: semiregular,
  },
  rhombitrihexagonal: {
    overview: 'Triangles, squares and hexagons repeat in a sixfold arrangement.',
    detail: 'At every vertex the cyclic order is 3.4.6.4: triangle, square, hexagon, square. The geometry comes from Tessella’s exact Lean generator.',
    tryThis: 'Follow one shared vertex and identify the triangle, square, hexagon and second square.',
    source: semiregular,
  },
  'truncated-trihexagonal': {
    overview: 'A square, a hexagon and a dodecagon meet at every vertex.',
    detail: 'Its vertex notation is 4.6.12. The regular pattern comes from the omnitruncation of the hexagonal tiling; simply cutting the vertices of a trihexagonal tiling does not produce these regular faces.',
    tryThis: 'Follow a vertex and count the four, six and twelve sides of its three surrounding tiles.',
    source: truncatedTrihexagonal,
  },
  penrose: {
    overview: 'Roger Penrose discovered families of tilings that can form ordered patterns without repeating on a regular grid.',
    detail: 'Matching rules govern how tiles meet and are essential to the mathematical aperiodicity of Penrose tilings. The golden ratio, approximately 1.618, appears in their geometry and substitution rules. A finite on-screen patch does not by itself establish aperiodicity.',
    tryThis: 'Switch between P1, P2 and P3 and compare their tile shapes.',
    source: penrose,
  },
  'ammann-beenker': {
    overview: 'The Ammann–Beenker family uses squares and 45° rhombi to create patterns with eightfold features.',
    detail: 'Named for Robert Ammann and F. P. M. Beenker, these nonperiodic tilings are related to the silver ratio, 1 + √2.',
    tryThis: 'Move the phason sliders and watch local tile rearrangements.',
    source: ammannBeenker,
  },
};

export function getTilingEducation(id: TilingType, params: PatternParameters): Education {
  const entry = education[id];
  if (id === 'ammann-beenker') {
    return params.ammannConstruction === 'multigrid'
      ? { ...entry, detail: `${entry.detail} This patch uses a multigrid construction.`,
        tryThis: 'Look for square-and-rhombus arrangements that suggest an eight-pointed star.' }
      : { ...entry, detail: `${entry.detail} Cut and project selects points from a four-dimensional lattice using a two-dimensional window.` };
  }
  if (id !== 'penrose') return entry;

  const variants = {
    P1: 'P1 uses pentagons, stars, boats and diamonds.',
    P2: 'P2 uses kites and darts.',
    P3: 'P3 uses thick and thin rhombi.',
  };
  return { ...entry, overview: `${entry.overview} ${variants[params.penroseType ?? 'P3']}` };
}
