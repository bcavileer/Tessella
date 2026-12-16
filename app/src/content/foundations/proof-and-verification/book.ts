import type { Book } from '../../types';
import { tilingWorkbench } from '../../tilings/instruments';
import { exactNumbers } from './chapters/exact-numbers';
import { whatAProofCheckerDoes } from './chapters/what-a-proof-checker-does';
import { exactModelsAndRuntimeCorrespondence } from './chapters/exact-models-and-runtime-correspondence';
import { machineProofsInHistory } from './chapters/machine-proofs-in-history';

export const proofAndVerification: Book = {
  title: 'Proof & Verification',
  description: 'Proof checkers, exact mathematical models, program correspondence, and machine-checked proof in mathematics.',
  msc: { primary: '68V20', secondary: ['03B35', '11R18'] },
  leanRoots: [
    'Tessella/Exact/Tilings/Periodic/*',
    'Tessella/Proofs/Tilings/Periodic/*',
    'Tessella/Proofs/Tilings/Penrose/*',
    'Tessella/Proofs/Tilings/AmmannBeenker/*',
  ],
  instruments: { workbench: tilingWorkbench },
  parts: {
    'proof-and-verification': {
      title: 'Proof and verification',
      intro: 'A proof checker tests formal derivations against a small logical kernel. Exact models state mathematical results without approximation; runtime correspondence asks how program output relates to those models.',
      chapters: {
        'what-a-proof-checker-does': whatAProofCheckerDoes,
        'exact-numbers': exactNumbers,
        'exact-models-and-runtime-correspondence': exactModelsAndRuntimeCorrespondence,
        'machine-proofs-in-history': machineProofsInHistory,
      },
    },
  },
};
