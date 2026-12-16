import type { Book } from '../../types';

export const e8: Book = {
  title: 'E8 & Exceptional Symmetry',
  description: 'What does symmetry in eight dimensions look like?',
  msc: { primary: '52C07', secondary: ['17B22', '20F55', '11R52', '52C23', '52B11', '68V20'] },
  leanRoots: ['Tessella/Exact/Lattices/E8/*', 'Tessella/Exact/Algebra/Icosian.lean', 'Tessella/Proofs/Lattices/*'],
  parts: {},
  instruments: {
    explorer: {
      title: 'Explore E8 in a plane',
      description:
        'In the E8 explorer, 240 points from the eight-dimensional arrangement are projected onto a plane. They appear in eight rings of 30, making one of the arrangement’s symmetries visible.',
    },
  },
};
