"""Best-first proof search over Pantograph goal states.

The search keeps every new goal state in a frontier, skips states it has already seen, and stops at a depth limit or an
expansion budget. Parent links give the whole tactic sequence when a goal closes, and every attempted step is kept in a
trace.

The two arms of an experiment differ only in `propose(state, n)`. A model and a fixed list of tactics get the same search.

Steps are ordered by the score of `TacticCandidate`: the cumulative token log-probability when the backend gives one, else
the logarithm of how often the model proposed the step. Only the first is the score BFS-Prover-V2 describes.
"""

from __future__ import annotations

import heapq
import itertools
from dataclasses import dataclass, field
from typing import Any, Callable


@dataclass
class SearchNode:
    node_id: int
    state: Any                     # pantograph GoalState
    depth: int
    parent_id: int | None = None
    tactic: str | None = None      # tactic applied to parent to reach this node
    score: float = 0.0             # cumulative proxy score (sum of log freq)


@dataclass
class SearchResult:
    solved: bool
    proof_path: list[str] = field(default_factory=list)
    nodes_expanded: int = 0
    nodes_created: int = 0
    max_depth_reached: int = 0
    trace: list[dict] = field(default_factory=list)
    exhausted: bool = False        # frontier emptied before budget ran out


def _state_key(state: Any) -> str:
    """Dedup key. Pantograph GoalState is not hashable; its printed form is the goal
    context and conclusion, which is exactly the identity we care about."""
    return str(state)


def best_first_search(
    server: Any,
    goal_expr: str | None,
    propose: Callable[[str, int], list],
    *,
    max_nodes: int = 24,
    max_depth: int = 6,
    n_samples: int = 8,
    root_state: Any = None,
) -> SearchResult:
    """Search for a proof of `goal_expr`.

    `propose(state_str, n)` returns ranked TacticCandidate objects (see
    bfs_tactic_generator.propose_tactics).

    Raises only on infrastructure failure. A goal that simply is not closed within
    budget returns `solved=False` — the caller must keep those two outcomes distinct.
    """
    import math

    # `root_state` lets a caller pass a state obtained from `load_sorry` instead of a goal expression. Statements from a
    # real file do not survive printing and re-parsing (universe metavariables, instance binders), so their goals have to
    # come from the elaborated file itself.
    if root_state is None:
        if goal_expr is None:
            raise ValueError("one of goal_expr or root_state is required")
        root_state = server.goal_start(goal_expr)
    counter = itertools.count()
    nodes: dict[int, SearchNode] = {}

    root = SearchNode(node_id=next(counter), state=root_state, depth=0)
    nodes[root.node_id] = root

    # max-heap on score via negation; tie-break on insertion order for determinism
    frontier: list[tuple[float, int, int]] = [(0.0, root.node_id, root.node_id)]
    seen: set[str] = {_state_key(root_state)}

    result = SearchResult(solved=False)

    while frontier and result.nodes_expanded < max_nodes:
        neg_score, _, node_id = heapq.heappop(frontier)
        node = nodes[node_id]
        if node.depth >= max_depth:
            continue

        result.nodes_expanded += 1
        try:
            candidates = propose(_state_key(node.state), n_samples)
        except Exception:
            raise  # infrastructure: propagate, never silently degrade

        for rank, cand in enumerate(candidates):
            edge = {
                "parent": node_id, "depth": node.depth, "tactic": cand.tactic,
                "rank": rank, "freq": round(cand.freq, 3),
                "logprob": (round(cand.logprob, 4) if cand.has_logprob else None),
            }
            try:
                nxt = server.goal_tactic(node.state, cand.tactic)
            except Exception as exc:
                edge.update(ok=False, error=str(exc)[:160])
                result.trace.append(edge)
                continue

            key = _state_key(nxt)
            solved = bool(nxt.is_solved)
            edge.update(ok=True, solved=solved, duplicate=key in seen)
            result.trace.append(edge)

            if solved:
                # walk parents to recover the tactic sequence
                path = [cand.tactic]
                cur = node
                while cur.parent_id is not None:
                    path.append(cur.tactic)
                    cur = nodes[cur.parent_id]
                result.solved = True
                result.proof_path = list(reversed(path))
                result.max_depth_reached = max(result.max_depth_reached, node.depth + 1)
                return result

            if key in seen:
                continue          # cycle or no-op tactic
            seen.add(key)

            # `cand.score` is the cumulative token log-probability when the backend supplies one (vLLM), and
            # log(sample frequency) otherwise (Ollama).
            child = SearchNode(
                node_id=next(counter), state=nxt, depth=node.depth + 1,
                parent_id=node_id, tactic=cand.tactic,
                score=node.score + cand.score,
            )
            nodes[child.node_id] = child
            result.nodes_created += 1
            result.max_depth_reached = max(result.max_depth_reached, child.depth)
            heapq.heappush(frontier, (-child.score, child.node_id, child.node_id))

    result.exhausted = not frontier
    return result
