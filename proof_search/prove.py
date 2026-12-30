"""Prove one goal from the command line, in one of three ways.

    python -m proof_search.prove "∀ a b : ℕ, a + b = b + a"                 the whole-proof agent
    python -m proof_search.prove "∀ n : ℕ, n + 0 = n" --with model          best-first search, steps from a model
    python -m proof_search.prove "∀ n : ℕ, n + 0 = n" --with tactics        best-first search, ten fixed tactics

The exit code is 0 if the goal was proved, 1 if it was not, and 2 if the prover could not run.
"""
from __future__ import annotations

import argparse
import json
import sys
import time

from proof_search.config import PROJECT

# The baseline a model has to beat: tried in this order at every state.
DEFAULT_TACTICS = [
    "rfl", "simp", "omega", "decide", "norm_num", "trivial",
    "exact?", "aesop", "linarith", "ring",
]


def search(goal: str, tactics: list[str] | None = None, *, max_nodes: int = 24, max_depth: int = 6, n_samples: int = 8,
           temperature: float = 0.8, timeout: int = 120) -> dict:
    """Best-first search on one goal. `tactics=None` asks the model; a list is used as it is, at every state.

    Both arms run the same search, so only the proposals differ. Raises only when the search could not run: "not proved"
    and "could not run" are different answers. If the model fails, that is an error too, never a switch to the fixed list.
    """
    from pantograph.server import Server
    from pantograph.utils import get_lean_path

    from proof_search.axiom_check import Closure, verify_closures
    from proof_search.bfs_search import best_first_search
    from proof_search.bfs_tactic_generator import TacticCandidate, propose_tactics

    if tactics is None:
        def propose(state: str, n: int):
            return propose_tactics(state, n=n, temperature=temperature)
    else:
        fixed = [TacticCandidate(tactic=t) for t in tactics]

        def propose(_state: str, _n: int):
            return fixed

    lean_path = get_lean_path(str(PROJECT)).decode().strip()
    with Server(imports=["Mathlib"], project_path=str(PROJECT), lean_path=lean_path, timeout=timeout) as server:
        r = best_first_search(server, goal, propose, max_nodes=max_nodes, max_depth=max_depth, n_samples=n_samples)
    out = {"solved": False, "proof": r.proof_path, "nodes": r.nodes_expanded, "steps_tried": len(r.trace), "check": ""}
    if r.solved:                                   # the search's own word is not enough: compile the proof again
        v = verify_closures([Closure("prover_goal", goal, "by\n  " + "\n  ".join(r.proof_path))], ["Mathlib"])["prover_goal"]
        out["solved"], out["check"] = v.sound, v.reason or f"axioms: {v.axioms}"
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("goal")
    ap.add_argument("--with", dest="how", choices=["agent", "model", "tactics"], default="agent")
    a = ap.parse_args()
    try:
        if a.how == "agent":
            from proof_search import prover_agent
            with prover_agent.heavy_lock():
                r = prover_agent.prove(a.goal, time.strftime("%Y%m%d-%H%M%S"))
        else:
            r = search(a.goal, DEFAULT_TACTICS if a.how == "tactics" else None)
    except Exception as exc:  # noqa: BLE001
        print(f"the prover could not run: {type(exc).__name__}: {exc}", file=sys.stderr)
        return 2
    print(json.dumps(r, ensure_ascii=False, indent=1))
    return 0 if r["solved"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
