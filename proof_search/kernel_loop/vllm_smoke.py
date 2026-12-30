"""Is the model server working? Run before a number from it is trusted.

Fails on the two signs of broken quantized weights seen so far, output that is only `!!!!` and missing or non-finite
log-probabilities, and when nothing is proposed for a trivial goal.
"""
from __future__ import annotations

import math
import sys

from proof_search.bfs_tactic_generator import propose_tactics

STATE = "⊢ ∀ (n : ℕ), n + 0 = n"


def main() -> int:
    cands = propose_tactics(STATE, n=8, temperature=0.8)
    tactics = [c.tactic for c in cands]
    print("smoke proposals:", [(c.tactic[:40], c.count, c.logprob) for c in cands])
    if not tactics:
        print("SMOKE FAIL: no proposals"); return 1
    if all(set(t.strip()) <= {"!"} for t in tactics):
        print("SMOKE FAIL: `!!!!` output (NaN-logits signature)"); return 1
    if any(c.logprob is None or not math.isfinite(c.logprob) for c in cands):
        print("SMOKE FAIL: missing or non-finite logprobs"); return 1
    print("SMOKE OK"); return 0


if __name__ == "__main__":
    raise SystemExit(main())
