import type { Series } from '../types';
import { proofAndVerification } from './proof-and-verification/book';

export const foundations: Series = {
  title: 'Foundations & Verification',
  description: 'Mathematical proof, exact models, and the relationship between formal results and computation.',
  books: { 'proof-and-verification': proofAndVerification },
};
