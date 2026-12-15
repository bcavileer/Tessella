export const BOOK_PATHS = {
  index: '/',
  book1: {
    home: '/book-1',
    explore: '/book-1/explore',
    proof: '/book-1/proof',
    part: '/book-1/part',
    chapter: '/book-1/chapter',
  },
  book2: {
    home: '/book-2',
    e8: '/book-2/e8',
  },
} as const;

export const BOOKS = [
  {
    number: 1,
    label: 'Book I',
    title: 'The Euclidean Plane',
    description: 'How do simple local rules produce patterns that cover the plane?',
    href: BOOK_PATHS.book1.home,
  },
  {
    number: 2,
    label: 'Book II',
    title: 'Higher Dimensions & Exceptional Symmetry',
    description: 'Explore higher-dimensional symmetry through the E8 root system.',
    href: BOOK_PATHS.book2.home,
  },
] as const;

export type BookNumber = (typeof BOOKS)[number]['number'];
