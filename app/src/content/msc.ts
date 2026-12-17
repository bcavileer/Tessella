// Authoritative MSC2020 subject graph. Every code and officialText is verified
// against references/MSC_2020.csv by msc.native.test.ts. MSC2020 text is © Mathematical
// Reviews and zbMATH Open, CC BY-NC-SA 4.0 (https://msc2020.org/).

export const MSC_AREAS = {
  '03-XX': 'Mathematical logic and foundations',
  '05-XX': 'Combinatorics',
  '11-XX': 'Number theory',
  '17-XX': 'Nonassociative rings and algebras',
  '20-XX': 'Group theory and generalizations',
  '37-XX': 'Dynamical systems and ergodic theory',
  '51-XX': 'Geometry',
  '52-XX': 'Convex and discrete geometry',
  '68-XX': 'Computer science',
  '82-XX': 'Statistical mechanics, structure of matter',
} as const;

export type MscAreaCode = keyof typeof MSC_AREAS;

export interface MscSubject {
  readonly code: MscCode;
  readonly area: MscAreaCode;
  readonly shortLabel: string;
  readonly officialText: string;
  readonly related: readonly MscCode[];
}

export const MSC_CODES = [
  '52C20',
  '52C23',
  '52C07',
  '52C17',
  '52B11',
  '11A05',
  '11J72',
  '20H15',
  '20F55',
  '11R18',
  '11R52',
  '11H31',
  '17B22',
  '37B15',
  '37B52',
  '68Q80',
  '05C10',
  '05C63',
  '82C26',
  '51M10',
  '03B35',
  '03D35',
  '68V20',
] as const;

export type MscCode = (typeof MSC_CODES)[number];

export const MSC_SUBJECTS: Readonly<Record<MscCode, MscSubject>> = {
  '11A05': {
    code: '11A05',
    area: '11-XX',
    shortLabel: 'Elementary number theory',
    officialText: 'Multiplicative structure; Euclidean algorithm; greatest common divisors',
    related: ['11J72', '11R18'],
  },
  '11J72': {
    code: '11J72',
    area: '11-XX',
    shortLabel: 'Irrationality',
    officialText: 'Irrationality; linear independence over a field',
    related: ['11A05', '11R18'],
  },
  '52C20': {
    code: '52C20',
    area: '52-XX',
    shortLabel: 'Tilings in 2D',
    officialText: 'Tilings in \\(2\\) dimensions (aspects of discrete geometry)',
    related: ['52C23', '20H15', '05C10', '51M10'],
  },
  '52C23': {
    code: '52C23',
    area: '52-XX',
    shortLabel: 'Aperiodic tilings',
    officialText: 'Quasicrystals and aperiodic tilings in discrete geometry',
    related: ['52C20', '11R18', '52C07', '37B52', '03D35'],
  },
  '52C07': {
    code: '52C07',
    area: '52-XX',
    shortLabel: 'Lattices in nD',
    officialText: 'Lattices and convex bodies in \\(n\\) dimensions (aspects of discrete geometry)',
    related: ['52C17', '11H31', '17B22', '52C23'],
  },
  '52C17': {
    code: '52C17',
    area: '52-XX',
    shortLabel: 'Packing & covering',
    officialText: 'Packing and covering in \\(n\\) dimensions (aspects of discrete geometry)',
    related: ['52C07', '11H31', '17B22'],
  },
  '52B11': {
    code: '52B11',
    area: '52-XX',
    shortLabel: 'nD polytopes',
    officialText: '\\(n\\)-dimensional polytopes',
    related: ['20F55', '11R52', '52C07'],
  },
  '20H15': {
    code: '20H15',
    area: '20-XX',
    shortLabel: 'Crystallographic groups',
    officialText: 'Other geometric groups, including crystallographic groups',
    related: ['52C20', '20F55'],
  },
  '20F55': {
    code: '20F55',
    area: '20-XX',
    shortLabel: 'Coxeter groups',
    officialText: 'Reflection and Coxeter groups (group-theoretic aspects)',
    related: ['17B22', '20H15', '52B11', '51M10'],
  },
  '11R18': {
    code: '11R18',
    area: '11-XX',
    shortLabel: 'Cyclotomic fields',
    officialText: 'Cyclotomic extensions',
    related: ['52C23', '11R52'],
  },
  '11R52': {
    code: '11R52',
    area: '11-XX',
    shortLabel: 'Quaternion algebras',
    officialText: 'Quaternion and other division algebras: arithmetic, zeta functions',
    related: ['17B22', '52B11', '11R18', '52C07'],
  },
  '11H31': {
    code: '11H31',
    area: '11-XX',
    shortLabel: 'Lattice packing',
    officialText: 'Lattice packing and covering (number-theoretic aspects)',
    related: ['52C07', '52C17', '17B22'],
  },
  '17B22': {
    code: '17B22',
    area: '17-XX',
    shortLabel: 'Root systems',
    officialText: 'Root systems',
    related: ['52C07', '20F55', '11R52', '52C17'],
  },
  '37B15': {
    code: '37B15',
    area: '37-XX',
    shortLabel: 'CA dynamics',
    officialText: 'Dynamical aspects of cellular automata',
    related: ['68Q80', '37B52', '05C63', '82C26', '03D35'],
  },
  '37B52': {
    code: '37B52',
    area: '37-XX',
    shortLabel: 'Tiling dynamics',
    officialText: 'Tiling dynamics',
    related: ['52C23', '37B15', '05C63'],
  },
  '68Q80': {
    code: '68Q80',
    area: '68-XX',
    shortLabel: 'Cellular automata',
    officialText: 'Cellular automata (computational aspects)',
    related: ['37B15', '03D35', '05C63'],
  },
  '05C10': {
    code: '05C10',
    area: '05-XX',
    shortLabel: 'Planar graphs',
    officialText: 'Planar graphs; geometric and topological aspects of graph theory',
    related: ['52C20', '05C63'],
  },
  '05C63': {
    code: '05C63',
    area: '05-XX',
    shortLabel: 'Infinite graphs',
    officialText: 'Infinite graphs',
    related: ['37B15', '37B52', '05C10', '68Q80'],
  },
  '82C26': {
    code: '82C26',
    area: '82-XX',
    shortLabel: 'Phase transitions',
    officialText: 'Dynamic and nonequilibrium phase transitions (general) in statistical mechanics',
    related: ['37B15', '52C23'],
  },
  '51M10': {
    code: '51M10',
    area: '51-XX',
    shortLabel: 'Hyperbolic geometry',
    officialText: 'Hyperbolic and elliptic geometries (general) and generalizations',
    related: ['52C20', '20F55'],
  },
  '03B35': {
    code: '03B35',
    area: '03-XX',
    shortLabel: 'Proof mechanization',
    officialText: 'Mechanization of proofs and logical operations',
    related: ['68V20'],
  },
  '03D35': {
    code: '03D35',
    area: '03-XX',
    shortLabel: 'Undecidability',
    officialText: 'Undecidability and degrees of sets of sentences',
    related: ['52C23', '68Q80', '37B15'],
  },
  '68V20': {
    code: '68V20',
    area: '68-XX',
    shortLabel: 'Formalized math',
    officialText: 'Formalization of mathematics in connection with theorem provers',
    related: ['03B35'],
  },
};

export function getMscSubject(code: MscCode): MscSubject {
  return MSC_SUBJECTS[code];
}

export function formatMscText(officialText: string): string {
  return officialText.replace(/\\\(([^)]+)\\\)/g, '$1');
}

export function getRelatedMscCodes(code: MscCode): readonly MscCode[] {
  return MSC_SUBJECTS[code].related;
}

/** A filter value is either one code (`52C23`) or a whole area (`52-XX`). */
export type MscSelection = MscCode | MscAreaCode;

export function isMscCode(value: string): value is MscCode {
  return (MSC_CODES as readonly string[]).includes(value);
}

export function isMscArea(value: string): value is MscAreaCode {
  return Object.hasOwn(MSC_AREAS, value);
}

export function mscAreaLabel(area: MscAreaCode): string {
  return MSC_AREAS[area];
}
