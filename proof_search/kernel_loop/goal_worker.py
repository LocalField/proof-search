"""The work on one goal, in a process of its own (see `common.run_tasks`).

  search_corpus_goal  pose a benchmark entry, search, and check the proof that was found
  achievability       pose an entry, and put its own proof through the same check
  fixed_control       a goal stated from scratch that must close, or must stay open

Each calls `touch()` around every step that can take time, so that the watchdog sees progress.
"""
from __future__ import annotations

import dataclasses
import subprocess
import tempfile
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from proof_search.kernel_loop.common import STALE_S, classify
from proof_search.kernel_loop.guard import screen

GATE_TIMEOUT = STALE_S  # a single gate compile past the watchdog window is hung anyway


def _lean_path(project: Path) -> str:
    from pantograph.utils import get_lean_path
    return get_lean_path(str(project)).decode().strip()


def _proposer(payload: dict, touch, sink: dict):
    """Screened proposal function with the `best_first_search` signature."""
    from proof_search import bfs_tactic_generator as btg
    from proof_search.bfs_tactic_generator import TacticCandidate, propose_tactics
    from proof_search.prove import DEFAULT_TACTICS

    arm = payload["arm"]
    temp = payload.get("temperature", 0.8)
    concurrent = payload.get("concurrent_samples", False)
    max_tokens = payload.get("max_tokens", 512)
    fixed = [TacticCandidate(tactic=t) for t in DEFAULT_TACTICS]

    def sample(state: str, n: int) -> list:
        if not concurrent:
            return propose_tactics(state, n=n, temperature=temp, max_tokens=max_tokens)
        # n independent single draws, issued together; merged exactly as propose_tactics
        # merges sequential draws (frequency ranking over the n samples).
        with ThreadPoolExecutor(max_workers=n) as ex:
            draws = list(ex.map(lambda _: propose_tactics(state, n=1, temperature=temp, max_tokens=max_tokens), range(n)))
        counts: Counter = Counter()
        order: list[str] = []
        for d in draws:
            for c in d:
                if c.tactic not in counts:
                    order.append(c.tactic)
                counts[c.tactic] += 1
        order.sort(key=lambda t: -counts[t])
        return [TacticCandidate(tactic=t, count=counts[t], n_samples=n) for t in order]

    def propose(state: str, n: int) -> list:
        touch()
        t0 = time.time()
        tr0 = btg.TRUNCATED[0]
        raw = fixed if arm == "baseline" else sample(state, n)
        sink["truncated"] += btg.TRUNCATED[0] - tr0
        if not raw:
            sink["empty_proposals"] += 1
        sink["propose_s"] += time.time() - t0
        sink["propose_calls"] += 1
        out = []
        for c in raw:
            t2, deny, applied = screen(c.tactic)
            if deny:
                sink["denied"].append({"tactic": c.tactic[:300], "reason": deny})
                continue
            if applied:
                sink["renamed"].append({"from": c.tactic[:300], "to": t2[:300], "rows": applied})
                c = dataclasses.replace(c, tactic=t2)
            out.append(c)
        touch()
        return out

    return propose


def _touching(srv, touch):
    """Count every tactic application as progress, so a slow-but-live expansion (`exact?`,
    `aesop`) is never mistaken for a hang by the watchdog."""
    orig = srv.goal_tactic

    def goal_tactic(state, tactic):
        touch(f"tactic: {tactic}")
        try:
            return orig(state, tactic)
        finally:
            touch()

    srv.goal_tactic = goal_tactic
    return srv


def _summarize(r, sink: dict) -> dict:
    classes: Counter = Counter()
    for e in r.trace:
        if not e.get("ok", True):
            classes[classify(e.get("error", ""))] += 1
    if sink["denied"]:
        classes["denied"] += len(sink["denied"])
    if sink["truncated"]:
        classes["truncated_sample"] += sink["truncated"]
    return {
        "proof_path": r.proof_path, "nodes_expanded": r.nodes_expanded,
        "nodes_created": r.nodes_created, "max_depth_reached": r.max_depth_reached,
        "edges_total": len(r.trace) + len(sink["denied"]), "edge_classes": dict(classes),
        "denied": sink["denied"], "renamed": sink["renamed"],
        "propose_s": round(sink["propose_s"], 1), "propose_calls": sink["propose_calls"],
        "truncated_samples": sink["truncated"], "empty_proposals": sink["empty_proposals"],
        "trace": r.trace,
    }


def _new_sink() -> dict:
    return {"denied": [], "renamed": [], "propose_s": 0.0, "propose_calls": 0,
            "truncated": 0, "empty_proposals": 0}


# ------------------------------------------------------------------------ corpus goal
def search_corpus_goal(payload: dict, touch) -> dict:
    from pantograph.server import Server
    from proof_search.bfs_search import best_first_search
    from proof_search.heldout_corpus import PROJECT, materialize, verify_heldout_closure

    e = payload["entry"]
    b = payload["budget"]
    rec = {"entry_id": e["id"], "module": e["module"], "name": e["name"], "tier": e["tier"],
           "arm": payload["arm"], "budget": b, "flags": payload.get("flags", []),
           "corpus": payload.get("corpus")}
    sink = _new_sink()
    propose = _proposer(payload, touch, sink)
    t0 = time.time()
    touch()
    with Server(imports=e["imports"] or ["Init"], project_path=str(PROJECT),
                lean_path=_lean_path(PROJECT), timeout=1800) as srv:
        gs = materialize(srv, e)
        touch()
        rec["materialize_s"] = round(time.time() - t0, 1)
        r = best_first_search(_touching(srv, touch), None, propose, root_state=gs, max_nodes=b["max_nodes"],
                              max_depth=b["max_depth"], n_samples=b["n_samples"])
    rec.update(_summarize(r, sink))
    if not r.solved:
        rec["status"] = "exhausted" if r.exhausted else "budget"
    else:
        rec["single_tactic"] = len(r.proof_path) == 1
        touch()
        proof = "by\n  " + "\n  ".join(r.proof_path)
        v = verify_heldout_closure(e, proof, timeout=GATE_TIMEOUT)
        rec["axiom_verdict"] = v
        rec["status"] = "closed_verified" if v["sound"] else "closed_unsound"
    rec["seconds"] = round(time.time() - t0, 1)
    return rec


# ---------------------------------------------------------------------- achievability
def achievability(payload: dict, touch) -> dict:
    """Can the loop pose this entry, and does the entry's own proof pass the check?"""
    from pantograph.server import Server
    from proof_search.heldout_corpus import (
        PROJECT, conclusion, materialize, probe_later_declarations, probe_self_reference,
        verify_heldout_closure,
    )

    e = payload["entry"]
    rec = {"entry_id": e["id"], "module": e["module"], "name": e["name"], "tier": e["tier"],
           "materialized": False, "goal_matches": None, "self_reference": None,
           "later_leaks": None, "gate": None}
    t0 = time.time()
    touch()
    try:
        with Server(imports=e["imports"] or ["Init"], project_path=str(PROJECT),
                    lean_path=_lean_path(PROJECT), timeout=1800) as srv:
            gs = materialize(srv, e)
            touch()
            rec["materialized"] = True
            rec["materialize_s"] = round(time.time() - t0, 1)
            rec["goal_materialized"] = str(gs)[-2000:]
            if e.get("goal_pp"):
                rec["goal_matches"] = conclusion(str(gs)) == conclusion(e["goal_pp"])
            rec["self_reference"] = probe_self_reference(srv, gs, e["name"])
            touch()
            rec["later_leaks"] = probe_later_declarations(srv, gs, payload.get("later", []))
            touch()
    except Exception as exc:  # noqa: BLE001 — recorded as a materialization failure
        rec["materialize_error"] = f"{type(exc).__name__}: {str(exc)[:300]}"
    touch()
    t1 = time.time()
    rec["gate"] = verify_heldout_closure(e, e["reference_proof"], timeout=GATE_TIMEOUT)
    rec["gate_s"] = round(time.time() - t1, 1)
    sr = rec["self_reference"] or {}
    flags = []
    if sr.get("short_closes") or sr.get("qualified_closes"):
        flags.append("mathlib_reachable")
    if rec["later_leaks"]:
        flags.append("later_leak")
    rec["flags"] = flags
    ok = rec["materialized"] and rec["gate"]["sound"] and rec["goal_matches"] is not False
    rec["status"] = "achievable" if ok else "fail"
    rec["seconds"] = round(time.time() - t0, 1)
    return rec


# ---------------------------------------------------------------------- fixed controls
def _gate_statement(statement: str, proof_path: list[str], project: Path) -> dict:
    from proof_search.axiom_check import ALLOWED_AXIOMS, AX_LINE, NO_AX, SORRY_AX

    src = ("import Mathlib\n\ntheorem kl_control : " + statement + " := by\n  "
           + "\n  ".join(proof_path) + "\n\n#print axioms kl_control\n")
    with tempfile.TemporaryDirectory() as td:
        f = Path(td) / "KlControl.lean"
        f.write_text(src)
        p = subprocess.run(["lake", "env", "lean", str(f)], cwd=project,
                           capture_output=True, text=True, timeout=GATE_TIMEOUT)
    out = p.stdout + "\n" + p.stderr
    axioms = None
    for m in AX_LINE.finditer(out):
        if m.group(1).endswith("kl_control"):
            axioms = [a.strip() for a in m.group(2).split(",") if a.strip()]
    for m in NO_AX.finditer(out):
        if m.group(1).endswith("kl_control"):
            axioms = []
    if axioms is None:
        return {"sound": False, "axioms": [], "reason": "no `#print axioms` verdict", "stderr": out[-600:]}
    if SORRY_AX in axioms or set(axioms) - ALLOWED_AXIOMS:
        return {"sound": False, "axioms": axioms, "reason": "axioms outside the accepted set"}
    return {"sound": True, "axioms": axioms, "reason": ""}


def fixed_control(payload: dict, touch) -> dict:
    from pantograph.server import Server
    from proof_search.bfs_search import best_first_search
    from proof_search.heldout_corpus import PROJECT

    b = payload["budget"]
    sink = _new_sink()
    propose = _proposer(payload, touch, sink)
    rec = {"control": payload["name"], "statement": payload["statement"],
           "expect": payload["expect"], "arm": payload["arm"], "budget": b}
    t0 = time.time()
    touch()
    with Server(imports=["Mathlib"], project_path=str(PROJECT),
                lean_path=_lean_path(PROJECT), timeout=1800) as srv:
        touch()
        r = best_first_search(_touching(srv, touch), payload["statement"], propose, max_nodes=b["max_nodes"],
                              max_depth=b["max_depth"], n_samples=b["n_samples"])
    rec.update(_summarize(r, sink))
    if r.solved:
        touch()
        v = _gate_statement(payload["statement"], r.proof_path, PROJECT)
        rec["axiom_verdict"] = v
        rec["status"] = "closed_verified" if v["sound"] else "closed_unsound"
    else:
        rec["status"] = "exhausted" if r.exhausted else "budget"
    closed = rec["status"] == "closed_verified"
    rec["control_pass"] = closed if payload["expect"] == "close" else rec["status"] in ("budget", "exhausted")
    rec["seconds"] = round(time.time() - t0, 1)
    return rec
