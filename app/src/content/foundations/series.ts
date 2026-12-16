import type { Series } from '../types';
import { proofAndVerification } from './proof-and-verification/book';

export const foundations: Series = {
  title: 'Foundations, Logic & Verification',
  description: 'Mathematical proof, exact models, and the relationship between formal results and computation.',
  mscPrefixes: ['03', '68V'],
  books: { 'proof-and-verification': proofAndVerification },
};
