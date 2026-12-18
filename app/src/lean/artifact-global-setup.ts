import { checkStamp } from '../../../scripts/artifact-fingerprint.mjs';

export default function setup(): void {
  for (const kind of ['figures', 'ledger'] as const) {
    const issue = checkStamp(kind);
    if (issue) throw new Error(issue);
  }
}
