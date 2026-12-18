import { checkStamp } from '../../../scripts/artifact-fingerprint.mjs';

export default function setup(): void {
  const issue = checkStamp('figures');
  if (issue) throw new Error(issue);
}
